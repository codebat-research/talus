# Architecture

This document describes how the code is organised, how it relates to the frozen paper
harness, and where each protocol step lives. It describes the code only. For the construction
and its analysis, read the paper.

Status: this version signs with ML-DSA-65, with the committees `(n, T)` = (3, 2), (5, 3),
(9, 5) and (19, 10). The decomposition, the sizing, the bridge, the nonce bound and the ledger
cap follow the parameter set, and the quick start, `mpc_bench` (`TALUS_BENCH_LEVEL`) and
`networked_party` take the level as an argument (`--level 44 | 65 | 87`, default 65). The library
refuses ML-DSA-44 and ML-DSA-87 up front: no committee of those levels is in `VALIDATED_SHAPES`,
because their per-level security parameters are not yet validated. Tests reach them only through
the test-only override. There is one implementation of the measured protocol, in the library:
every step of a signing attempt runs in `talus_mpc::protocol` over `Transport` (the exact
decomposition on shares, the clearance bit, the generation of verified Beaver triples and daBits,
the allocation of that material with the main bank's sizing and the refill rule, the nonce
dealing with its range check, the full-field masks, `[W] = A[Y]` with the masked opening of
`B'`, the GF(2^8) bridge of `w1`, the entry, online round 1, online round 2 with aggregation and
FIPS 204 verification, and the repeat request); the order of an attempt is the driver
`talus_mpc::attempt::run`; one member's measured preprocessing is
`talus_mpc::preprocessing::MemberSteps`; the durable one-use ledger is `talus_mpc::durable_ledger`
(storage, so outside `protocol`). Its callers: `talus_mpc::local` (a whole committee in one
process: the quick start, `mpc_bench`, the library goldens) and the networked binary
`networked_party` (one process per member over the mTLS mesh), which reproduces the frozen
harness's golden transcript and signature byte for byte. A default build of `networked_party`
contains only the measured path; its test variants and test fixtures are
`crates/talus-bench/src/bin/networked_party/test_paths.rs`, compiled only with the TEST-ONLY
feature `test-deterministic`. A production build of `talus-mpc` takes a member's private
randomness only from the operating system: the steps that take a caller's generator are public
only in test builds, and the observer hooks of `MemberSteps` see only public values. The
single-process CEF path is `talus_mpc::legacy_cef`, compiled only with the feature `legacy-cef`.
The frozen paper binaries (`e2e_v651_tags`, `e2e_v651_latency`, `gen_bound_fixture_v441`) keep
their own copy of the protocol, unchanged, for reproducibility.

## 1. Crates

| Crate | Job | Notes |
|---|---|---|
| `talus-core` | ML-DSA primitives (FIPS 204 encoding, `Decompose`, `UseHint`, NTT, `ExpandA`), the three parameter sets (`level.rs`), field arithmetic, Shamir sharing, a plaintext CEF oracle (`cef.rs`, used only by its own tests) | no networking, no MPC |
| `talus-mpc` | `protocol`: the networked steps (one party per call, over `Transport`): decomposition, clearance, bank generation, nonce dealing and range check, full-field masks, masked opening, the GF(2^8) bridge, entry, online rounds 1 and 2, aggregation, the repeat request. `attempt`: the driver of one signing attempt. `preprocessing`: one member's preprocessing in the measured configuration. `local`: a whole committee in one process (one thread per member over `InProcessNetwork`). Key generation (`dealer_free_keygen`, single process), ledgers, blame. `legacy_cef` (feature `legacy-cef` only): the former single-process CEF path and `TalusSession` | the quick start, `mpc_bench` and the library goldens use `local`; `networked_party` uses `preprocessing` (measured path), `protocol` and `attempt`; only the legacy demo binaries use `legacy_cef` |
| `talus-bench` | the **networked** side: the mTLS mesh (`net_mesh`, `tls`, `framing`, `net_config`; `net_mesh::Party` implements `Transport`), the transcript recorder (`transcript`), networked gadgets (`net_*`), the frozen paper harness, `networked_party` (one member over the mesh, on the library's steps; its test variants and fixtures in `networked_party/test_paths.rs`, feature `test-deterministic` only) and its fault-switch build `networked_party_faults` (feature `fault-injection` only), the legacy coordinator/signer demo (feature `legacy-cef` only), benchmarks | the paper's measurements come from the frozen harness |

### Two implementations of one protocol

1. **Legacy CEF path** (`talus_mpc::legacy_cef`, compiled only with the feature `legacy-cef`):
   nonce DKG, range proof, per-member decomposition, masked opening of `B`, then the **CEF**
   carry elimination on shares, the clearance filter, and the two online rounds, all parties in
   one process. The CEF needs `2|C|(alpha-1) < q`, so this path supports at most 8 parties at
   ML-DSA-65/87 and 22 at ML-DSA-44 (`check_library_params`). No library
   path, example, benchmark or default binary uses it; only the legacy coordinator/signer demo
   (`setup`, `distributed_*`, talus-bench feature `legacy-cef`) and the module's own tests do.
2. **Harness path** (`crates/talus-bench/src/bin/e2e_v651_tags.rs`, frozen): the construction
   measured in the paper. Each member deals its own nonce contribution, a range check runs
   on the shared contributions, `[W] = A[Y]` is computed on shares, a full-field mask `R` is
   generated from verified daBits, `B' = W + R` is opened, and **exact FIPS 204 decomposition
   runs on shares** (`W = (B' - R) mod q`, then `Decompose`), followed by the clearance bit,
   the Round-1 row commitment, and the two online rounds. It runs only at `n = 5, T = 3`,
   ML-DSA-65, with the signing set `{1, 2, 3}`.

The library has one implementation, shaped like path 2, and its preprocessing is one piece of
code, `talus_mpc::preprocessing::MemberSteps`:
- in one process, the quick start, `mpc_bench` and the library goldens run it at every member
  (`talus_mpc::local`, with `talus_mpc::attempt::run`), with `Options::measured`, `Randomness`
  and no hooks;
- on the networked measured path (`--ncheck nq`, `--kn 1280`, `--qmask`, the defaults),
  `crates/talus-bench/src/bin/networked_party.rs` builds one `MemberSteps` per run and hands it
  to `attempt::run` through its `Steps`: `generate_bank`, a barrier of the committee (round 1),
  then `prepare`. The binary passes its `Options` (the test profile's encoding, `--bit-check`,
  `--chunk-bytes`, `--qres`, `--k`) and its hooks (`PartyHooks`, a `Hooks`, which only observe:
  stage marks and result-line fields, the expected outcome of the nonce cheats; they see only
  public values). Only a build with the TEST-ONLY feature `test-deterministic` (enabled by
  `raw-transcript` and `fault-injection`) has the deterministic test profile, and passes also
  its seed rules (`PartyStreams`, a `RandomStreams`: the frozen harness's TEST seeds) and its
  test hooks (`PartyHooks` as `TestHooks`: the allocator's controls and `--alloc-cheat` fixture,
  the boundary values of the nonce, and the observers of the dealt nonce and the decomposition
  that the golden diagnostic and `--prefix` need); with the feature `fault-injection` also its
  injectors per step (`StepFaults`). A default build runs only `--profile os-model`, and every private stream
  comes from the operating system. The harness goldens pin this path byte for byte against the
  frozen harness, so they also pin `MemberSteps`; the library goldens pin it in one process.

Online, the binary's entry, rounds 1 and 2, aggregation with FIPS 204 verification and repeat
request call `talus_mpc::protocol`, and so do the allocator with its sizing and refill rule
(`protocol::allocator`) and the durable one-use ledger (`talus_mpc::durable_ledger`). The test
variants (`--ncheck masked`, `dp`, `--kn` below 1280, `--ncheck-only`; `--mask-mode five`, `dabit2`
with `--qmask false`) and the test fixtures are in `networked_party/test_paths.rs`, compiled only
with the feature `test-deterministic` (a default build has entry points there that refuse them):
the variants' bank generation (`generate_main_bank`, `install_allocator`, sized for the variant),
nonce dealing and check (`nonce_step`, `nonce_input_check`, `nonce_range_check` with the partial
check, `nonce_check_masked`, `nonce_check_dp`, `link_check`), `[W] = A[Y]` (`commitment_share`),
the test masks and the opening of `B'` (`open_bprime`), a variant stopping before the conversion;
the allocator's controls and `--alloc-cheat` fixtures, the test profile's boundary values of the
nonce, the `--prefix` exposure, the circuit self-test and the golden diagnostic. The full-field
masks, the decomposition, the clearance and the bridge exist only in `MemberSteps`. Its `main` is a
dozen lines over one function per protocol phase.

**What a build gives `networked_party`.** A default build: the measured path under `--profile
os-model` only, every private stream from the operating system. A build with `test-deterministic`
(also through `raw-transcript`, `fault-injection` or `--all-features`, since Cargo unifies features
per package build): in addition the deterministic test profile, the test variants and fixtures and
the public test steps of talus-mpc; with `unvalidated-params` (also through `--all-features`) the
committee override `--unvalidated-params`. The library fault switches stay refused by
`networked_party` in every build (only `networked_party_faults` accepts them). Every test path is
still chosen at run time, and `os-model` refuses all of them. A binary of such a build is a test
binary; CI checks that the default feature tree has none of these features.

### Data flow of the harness (one process per party)

```text
config + PKI ──> Party::establish_bound (mTLS mesh, net_mesh)
key fixture  ──> dealer_free_keygen (same seed in every process; each keeps only its share)
bank         ──> gen::gen_bank (networked_party: protocol::bank::generate): Beaver triples
                 (GF(2^8), F_q) and daBits, checked, then Alloc (networked_party:
                 protocol::allocator; it binds every slice to (entry, attempt, bank, phase,
                 point))
 1  nonce    ──> deal own contribution to all of C; nonce_check_nq (range check, before use)
                 (networked_party: protocol::nonce::{deal_contribution, range_check})
 2  [W]      ──> A·[Y] on the pooled share (local)
                 (networked_party: protocol::masked_opening::commitment_share)
 3  masks    ──> with --qmask: q_masks (F_q random bits, in-range selection)
                 (networked_party: protocol::masks::full_field_masks);
                 mask-mode five / dabit2 test variants: privately sampled masks with
                 independent arithmetic and Boolean dealing (3b: mask-link check)
 5  open B'  ──> broadcast [W + R], open_checked (degree check)
                 (networked_party: protocol::masked_opening::open_masked_commitment)
 6  convert  ──> qe::Eng::convert: W = (B' - R) mod q on bits, Decompose -> [w1], [x]
                 qe::Eng::bcc_f: per-coordinate clearance bit; and_lanes; open accept bit
                 (networked_party: protocol::{decompose::convert, clearance})
                 qbridge: [w1] from F_q to GF(2^8) via daBits
                 (networked_party: protocol::bridge::to_binary)
 7  entry    ──> row of [w1] bits, commit_row + salt -> leaf; gather leaves; echo commitment
                 (networked_party: protocol::entry::commit_entry)
 8  round 1  ──> request (coordinator) -> preflight -> ledger consume -> reveal row;
                 RevealSet checks leaves and tags; reconstruct w1; decode_reconstructed_w1_bits
                 (networked_party: protocol::online::round1::run, with the binary's ledgers)
 9  round 2  ──> c = H(mu, w1); z_i = compute_partial_response_mpc; party 1 aggregates z,
                 checks the norm, computes hints, verifies with FIPS 204
                 (networked_party: protocol::online::round2::run, which calls
                 protocol::online::aggregate::aggregate at the coordinator)
10  replay   ──> repeat request refused by the ledger
                 (networked_party: protocol::online::repeat::run, with the binary's ledgers)
```

The numbers are the step comments in the harness source.

### Where things are wired together

- The mesh: `talus_bench::net_mesh::Party` (async, tokio). Rounds are `u64` tags; a receiver
  waits for one payload per expected sender. It records its typed sends in the opt-in
  transcript recorder used by the golden tests (`talus_bench::transcript`); the library's sends
  are recorded by the `Transport` wrapper `transcript::Recording`, which shares the recorder.
- Gadgets over the mesh: `net_and` (Beaver AND, `open_bits`, `deal_triples`), `net_and_batch`
  (`bit_gt_batch`), `net_cef_batch` (batched conversion and clearance), `net_add`, `net_vss`,
  `net_openb`, `net_nonce`, `net_pipeline`. Several of these are used by the frozen harness,
  so their behaviour is pinned by the harness golden.
- Fault injection: inline `if id == 5 && cheat == "..."` branches in the harness (51 switches,
  `docs/NEGATIVE_TESTS.md`). On the library path, the switches of the moved steps (`--cheat
  n_*`, `--chunk-cheat`, `--agg-fault`, the new `--conversion-fault`, `--qcheat q_sqbad`,
  `q_nonsq`, `q_s0`, `q_mref`, `q_dbad`, `--entry-cheat`, `--req-cheat` and `--r1-cheat`) build
  a `FaultInjector` instead. These switches exist only in the test binary
  `networked_party_faults`, which compiles `networked_party.rs` and which Cargo builds only with
  the `talus-bench` feature `fault-injection` (`required-features`); `networked_party` refuses
  them in every build. The switches of the mask test variants (`--cheat link`, ...) are still
  inline harness code; `networked_party` accepts them under the test profile, like the frozen
  harness (the os-model profile refuses every switch).
  Cargo unifies features per package build, so a build with the feature links the hooks into
  every binary of the package; CI checks that the default build has none, and its job
  `faults` runs the build with the feature.
- Committee shape: fixed in the frozen harness (`ensure!(n == 5 && t == 3)` in `main`,
  `NP = 5`, `TD = 2`, `KC = 3` in `mod gen`, signing set `[1, 2, 3]`, party 1 as coordinator,
  fixed daBit suppliers). In `networked_party`, `n` and `T` come from the configuration and the
  signing set from `--signing-set`, the configuration's `signing_set` or the `T` smallest ids;
  its test fixtures act through parties derived from them (`Roles`: the last party, the one
  before it, the first party, the coordinator and the second and last member of `S`).
  Every context passes one gate, `Ctx::new(net, T, level)` (`protocol::committee`): the shape
  rule `T >= 2`, `n >= 2T - 1`, `n <= 255`; only `n = 2T - 1`, the committees the paper's analysis
  covers; and the parameter sets and committees whose security parameters are derived
  (`VALIDATED_SHAPES`: ML-DSA-65 with `(3, 2)`, `(5, 3)`, `(9, 5)`, `(19, 10)`; only `(5, 3)` has
  measured evidence). The steps generic over the parameter set (entry, rounds 1 and 2) refuse any
  other than their context's (`Ctx::require_level`). Tests reach other committees and levels only
  through `Ctx::unvalidated` (feature `unvalidated-params`; in the library's in-process path
  `local::unvalidated::{keygen, sign}`, in `networked_party` `--unvalidated-params`), which keeps
  the shape rule. `protocol::bank` takes `(n, T)` from
  its context and picks the daBit suppliers by rule (the `T` smallest ids, which is
  `{1, 2, 3}` at `(5, 3)`); its check parameters are named constants with their source
  (`protocol/bank/params.rs`), and the bucket sizes of the refill and bridge batches follow `T`
  (`protocol/bank/bucket_bound.rs`: the smallest `g` whose bound over `T` suppliers is at most the
  batch's measured `(5, 3)` bound; 206 and 23 at `T = 3`); it refuses `n > 255` (the GF(2^8)
  evaluation points). `protocol::nonce` derives its bound `b = gamma1 / n` and the bit width
  of the range check from the committee size (`protocol/nonce/params.rs`); its `range_check`
  takes only lanes that cover every coefficient once and returns the accepted nonce as a
  `CheckedNonce`, the only form `talus_mpc::attempt` takes. The signing set has exactly `T`
  members. The durable ledger's namespace labels `ML-DSA-65`, `C5T3` are frozen format labels
  (`Scheme::v1(T)`); the entry context binds `(level, n, T, S)` into the sid. `protocol::nonce`,
  `masks` and `masked_opening` refuse `T < 2` and `n < 2T - 1` up front
  (`protocol::require_checked_openings`), and so does `protocol::bridge`. `protocol::entry`,
  `online::round1`, `round2` and `repeat` take the signing set and the coordinator as inputs.

## 2. Layout

```text
talus-core                 ML-DSA primitives, parameter sets, field and ring arithmetic,
                           Shamir sharing. No MPC, no I/O.

talus-mpc
  protocol/                one module per protocol step (names follow the paper's steps)
    keygen.rs              distributed key generation (not done; see below)
    bank/                  triple and daBit generation and their checks; bucket_bound.rs:
                           the daBit bucket size per T (exists)
    allocator/             one-use allocation of the material, main bank sizing, refill rule
                           (exists)
    nonce/                 nonce contributions and the range check (exists)
    masks/                 full-field masks from random F_q bits (exists)
    masked_opening.rs      W = A y on shares, masked opening of B' (exists)
    decompose.rs           exact decomposition on shares (exists)
    clearance.rs           clearance bit and the aggregate accept bit (exists)
    bridge.rs              the bits of w1 from F_q to GF(2^8) via daBits (exists)
    entry.rs               Round-1 row, leaf, commitment echo (exists)
    online/round1.rs       request, preflight, ledger, reveal, reconstruction (exists)
    online/round2.rs       challenge, partial responses (exists)
    online/aggregate.rs    combination of z, norm and hint checks, FIPS 204 verification (exists)
    online/repeat.rs       repeat request refused by the one-use ledger (exists)
    online/signing_set.rs  the signing-set check of every online step (exists)
    committee.rs           the committee gate of every context: shape rule, n = 2T - 1,
                           validated (level, n, T) (exists)
  durable_ledger.rs        durable one-use ledger: tombstone files (exists; storage, so
                           outside protocol)
  attempt.rs               the driver of one signing attempt, its ledger key context and
                           the combination of the member's ledgers (exists; outside protocol,
                           since it opens the durable ledger)
  preprocessing.rs         one member's preprocessing of an attempt in the measured
                           configuration, as the driver's AttemptSteps (exists)
  local.rs                 a whole committee in one process: keygen fixture, one thread per
                           member over InProcessNetwork, attempts until one signs (exists)
  legacy_cef/              the former single-process CEF path; feature legacy-cef only, no
                           library caller (exists; to be removed with the legacy demo)
  transport.rs             Transport trait + in-process implementation (exists)
  transport/mtls.rs        mTLS implementation, moved from talus-bench::net_mesh (not done;
                           see below)
  testing.rs               FaultInjector trait + NoFaults (exists; only with the
                           `fault-injection` feature); concrete injectors only in tests and
                           the harness

talus-bench                thin binaries: parse arguments, load config, call talus-mpc,
                           print results. No protocol logic. The frozen binaries stay as they are.
  src/net_mesh.rs, tls.rs  the mTLS mesh (implements Transport) (exists)
  src/transcript.rs        the transcript recorder, a Transport wrapper (exists)
  src/bin/networked_party.rs        one member over the mesh: arguments, configuration, mesh,
                                    hooks, output lines; the measured path (exists)
  src/bin/networked_party/test_paths.rs  its test variants and fixtures; feature
                                    test-deterministic only (exists)
  src/bin/networked_party_faults.rs the same binary with the fault switches; feature
                                    fault-injection only (exists)
  src/bin/e2e_v651_*.rs, gen_bound_fixture_v441.rs, v584/consts.rs
                                    the frozen paper binaries (unchanged)
```

Not done in this version: a
networked key generation (`protocol/keygen.rs`; key generation is still `talus_mpc::keygen`, one
process), and moving the mTLS mesh into `talus-mpc::transport` (it stays in `talus-bench`, so the
library does not pull in tokio and rustls).

Layer rules:

- `talus-core` depends on nothing in this workspace.
- `talus-mpc::protocol` uses `talus-core`, `Transport` and `FaultInjector`, and nothing that
  does I/O directly.
- Only `transport` implementations open sockets or read certificates.
- Binaries hold argument parsing, configuration and printing. Committee size, threshold and
  signing set come from configuration, never from constants.

### `Transport` (in `talus-mpc/src/transport.rs`)

`my_id`, `peers`, `send_to(round, to, bytes)`, `broadcast(round, bytes)`,
`recv_round(round, from) -> map sender -> bytes`, `bytes_sent`. Payloads are bytes; each
protocol module serialises its own messages. Sender identity is the authenticated link.
`InProcessNetwork` gives endpoints for single-process tests whose receives wait (with an
optional round timeout), so each party's multi-round future can run concurrently. The mTLS
mesh implements the same trait (`net_mesh::Party`): a payload goes out as the payload of a
mesh frame, exactly as the typed sends put a bincode message there, so a protocol module that
encodes its messages as bincode does sends the same bytes as the harness. The transcript
recorder is `talus_bench::transcript`: `Recording` is a `Transport` wrapper (record, then
forward), so the mesh's `Transport` implementation carries no test hook; the mesh still records
its own typed sends, which the frozen harness uses. The raw-payload part
(`TALUS_TRANSCRIPT_RAW_ROUNDS`, which writes message payloads, secret shares included) exists
only with the `talus-bench` feature `raw-transcript`, which only the harness golden test
enables.

### `FaultInjector` (in `talus-mpc/src/testing.rs`)

`tamper(point, party, target)` and `force_branch(point, party)`, both no-ops by default;
`NoFaults` is the injector for an unmodified test run. A `FaultPoint` names a protocol step
(nonce contribution, nonce shares, mask words, declared point, chunk, Round-1 reveal, ...),
and a `FaultTarget` carries the value in one of a few shapes. The module is compiled only with
the `talus-mpc` feature `fault-injection` (and in the crate's own unit tests), so production
builds carry no fault hooks. The harness switches map onto fault points as follows:

| Harness switch family (`docs/NEGATIVE_TESTS.md`) | Fault point |
|---|---|
| `--cheat n_lo`, `n_hi`, `n_wrap`, `n_cancel` (value faults) | `NonceContribution` |
| `--cheat n_badshare`, `n_cancelpoly` | `NonceShares` |
| `--cheat n_maskmis`, `n_qbit2`, `n_qbitm1` | `NonceBits` (the bits of `sigma` before they are shared, field elements); `--ncheck masked`: `MaskBoolean` (the mask words before they are shared, offered by the binary); `--ncheck dp`: the binary hands the words `sigma` to the same injector (`NonceFaults::sigma_word`), where only `n_maskmis` acts, as in the frozen harness |
| `--cheat link`, `alias`, `cancel`, `cancelpoly`, `badarith` | `MaskArithmetic` / `MaskBoolean` |
| `--cheat nonbit`, `badpoly` | `MaskBoolean` |
| `--cheat badpoint` | `DeclaredPoint` |
| `--qcheat q_sqbad` | `BitGeneration` (`FieldAt`: the shares of the first opened square, round 1 500 000 001) |
| `--qcheat q_dbad` | `BitGeneration` (`FieldAt`: the shares of `d = x XOR r` of the bridge's opening, round 1 470 000 001) |
| (no harness switch; library unit test `a_wrong_response_gives_no_valid_signature`) | `Round2Response` (the encoded partial response a member sends to the coordinator, bytes) |
| `--qcheat q_s0`, `q_nonsq` | `OpenedSquares` (`FieldAt`: the first opened squares, edited at every party) |
| `--qcheat q_mref` (branch fixture) | `force_branch(MaskRefill)` |
| `--agg-fault badd`, `zsplit` | `AggregateCheck` (`badd`: the packed relation bits of a claim, `Bytes`; `zsplit`: the aggregate value to one peer, `Message`) |
| `--chunk-cheat dup`, `trunc` | `Chunk` (the frames of one chunked message to one peer, `Chunks`) |
| `--entry-cheat cor_nonbit` | `Round1Row` (the row before its leaf, bytes) |
| `--req-cheat msg`, `sid`, `quorum` | `SigningRequest` (the coordinator's encoded request, bytes) |
| `--r1-cheat tag`, `leaf` | `Round1Reveal` (the encoded reveal a member sends, bytes) |
| `--alloc-cheat *` | none: these corrupt the allocator's state directly; in the library they become unit tests of the allocator |
| (no harness switch; `networked_party --conversion-fault skew`) | `ConversionOpening`: the shares a party sends in every checked opening of `protocol::checked_open` (the decomposition and clearance circuit, its AND tree and the accept bit, and the mask range check, which uses the same lane engine). `networked_party` installs the injector only in the step-6 context. Used by the unit tests `a_share_off_the_polynomial_aborts_every_party`, `a_fault_in_a_later_opening_aborts_at_that_opening` and the negative case `conversion skew` |

## 3. Protocol steps: where they are and where they go

"Paper step" names the steps of the protocol section and the appendices on conversion and
preprocessing. Line numbers are not given because they drift; search for the function name.
`tags.rs` is `crates/talus-bench/src/bin/e2e_v651_tags.rs` (frozen).

| Paper step | Current location (file: function) | Target module |
|---|---|---|
| Key generation | `talus-mpc/src/keygen.rs: dealer_free_keygen` (single process; uses `f_rand`, `dkg::open_coeffs_checked`). The harness calls it as a fixed-seed fixture in every process (`tags.rs: main`, "TRUSTED TEST KEY FIXTURE") | `talus_mpc::protocol::keygen` (networked over `Transport`; not done in this version, see section 2) |
| Nonce generation and range check | **Moved:** `talus-mpc/src/protocol/nonce/`: `dealing.rs: sample_contribution`, `deal_contribution` (`tags.rs: main` step 1, own contribution dealt with `shamir`); `range_check.rs: range_check` (`tags.rs: nonce_check_nq`, step 1b: bit dealing, bitness products, residue opening, comparator, flags; helpers `own_sigma_bits`, `deal_bits`, `check_bits`, `compare`); parameters `params.rs` (`NonceParams`, `check_lanes`, `NonceRounds::NETWORKED_RUN`, `range_check_triples`). Called by `preprocessing.rs: MemberSteps::prepare` (the measured path of every caller, `networked_party` included) and, for the test variants, by `networked_party/test_paths.rs: nonce_step` and `nonce_range_check`. The frozen harness keeps its own copy. Not moved: the test variants `nonce_check_masked`, `nonce_check_dp` and their helper `link_check` (in `networked_party/test_paths.rs`; their `n_maskmis` edit acts through the nonce step's `FaultInjector`, offered by the binary through `variant_fault`). Library reference (different method): `nonce_gen.rs: nonce_dkg`, `bounded_nonce.rs: prove_bounded_nonce`, `verify_committee_binding` | `talus_mpc::protocol::nonce` (done) |
| Exact decomposition on shares | **Moved:** `talus-mpc/src/protocol/decompose.rs: convert` (`sub_mod_q`, then `decompose`, which runs `decompose_alpha_1023` at `gamma2 = (q - 1) / 32` and `decompose_alpha_93` at `(q - 1) / 88`, ML-DSA-44; output widths `high_bits`, `low_bits`; inputs from `public_word`, `shared_word`), on the lane circuit `protocol/lanes.rs: LaneCircuit` with the bit gadgets of `protocol/bits.rs` and the Beaver products and checked openings of `protocol/checked_open.rs`. Called by `preprocessing.rs: MemberSteps::prepare` (step 6; `networked_party` through it). The frozen harness keeps its own copy (`tags.rs: qe::Eng::convert`), and its bit-gate variant `net_cef_batch.rs: convert_batch` is not moved. Legacy reference (different method, feature `legacy-cef`): `decompose.rs: decompose_and_deal`, then `legacy_cef/cef.rs: cef_combine_coord` (CEF) | `talus_mpc::protocol::decompose` (done) |
| Clearance bit | **Moved:** `talus-mpc/src/protocol/clearance.rs: lane_pass` (per coefficient) and `accept_bit` (AND tree over the coefficients, then the checked opening of the one bit); sizing `products_per_lane`, `tree_triples`; round layout `RoundPlan::NETWORKED_RUN`. Called by `preprocessing.rs: MemberSteps::prepare` (step 6; `networked_party` through it). The frozen harness keeps `tags.rs: qe::Eng::{bcc_f, and_lanes}`; variants `net_cef_batch.rs: bcc_f_lanes_batch`, `bcc_aggregate_batch` are not moved. Legacy reference (feature `legacy-cef`): `legacy_cef/bcc.rs: bcc_pass` | `talus_mpc::protocol::clearance` (done) |
| Triple / daBit generation | **Moved:** `talus-mpc/src/protocol/bank/`: `mod.rs: generate` (the whole bank; `gen::gen_bank`) and `fresh_fq_triples` (`gen::q_bank`); `triples.rs: verified_triples` (`gen::factory`: dealing, king multiplication, public-coin product check, VALID); `dabits.rs: verified_dabits` (supplier dealing, shuffle, claims, audits, residual or aggregate check, VALID, XOR); helpers `dealing.rs` (`gen::deal_flight`), `multiply.rs` (`gen::king_flights`, `gen::beaver`), `coin.rs` (`gen::coin`), `chunks.rs` (`gen::chunked_flight`), `shuffle.rs`, `manifest.rs` (`E4Manifest`), `field.rs`, `extension.rs`, `poly.rs`, `flights.rs`; parameters `params.rs`. Called by `preprocessing.rs: MemberSteps::generate_bank` (main bank; `networked_party` through it, and `networked_party/test_paths.rs: generate_main_bank` for the test variants) and, through `protocol::allocator::refill`, by the refill bank of a mask round and the fresh F_q fallback. The frozen harness keeps its own `mod gen`. Library reference: `dabit.rs: dabit`, `f_rand.rs: edabit` (single process, trusted shapes) | `talus_mpc::protocol::bank` (done) |
| Allocation of preprocessing material (one use per entry and attempt) | **Moved:** `talus-mpc/src/protocol/allocator/`: `mod.rs: Allocator` (`tags.rs: Alloc`, `BankS`: `gf_triples`, `dabits`, `fq_triples`, `add_refill_bank`, `add_fq_bank`, `seal`, `summary`; `AllocError` with the harness's texts), `controls.rs: run` (the `alloc_controls[...]` self-checks of `main`), `fixtures.rs` (`--alloc-cheat`: `Fixture::from_switch`, `apply`), `sizing.rs: MainBank::plan` (the main bank's counts in `main`: `n_gf`, `n_da`, `n_qx`, `q_res_n`, bucket parameters), `refill.rs: refill_bank` (`refill_bank`: one batch per pending coordinate, bank id = round) and `take_fq_triples` (`q_take`, `QBANK`, `QFRESH`: the reserve and the lazy fresh F_q bank). Called by `preprocessing.rs: MemberSteps` (main bank, reserve, `take_fq_triples` for the masks) and, for the test variants, by `networked_party/test_paths.rs: generate_main_bank`, `install_allocator`, `refill_bank` and the thin `alloc_*` wrappers (which convert GF(2^8) triples into the gadgets' `TripleShare`); sealed by `talus_mpc::attempt::run` before the ledger consumes the entry | `talus_mpc::protocol::allocator` (done) |
| Full-field masks | **Moved:** `talus-mpc/src/protocol/masks/`: `mod.rs: full_field_masks` (`tags.rs: q_masks`: candidates, range flags, selection, refill; helpers `candidate_word`, `select`, `RangeStage::flags`), `random_bits.rs: random_bits` (`q_rand_bits`, `q_square_open`, `q_sqrt`, `q_mpow`), `params.rs` (`MASK_BITS`, `CANDIDATES_PER_COORDINATE`, `SELECTION_ROUND_STOP`, `MaskRounds::NETWORKED_RUN`, `range_products_per_word`). `preprocessing.rs: AllocatorTriples` (`MaskTripleSource`) wraps the allocator and the lazy fallback bank (`q_take`). Called by `MemberSteps::prepare` (step 3; `networked_party` through it). Not moved: the test variants `--mask-mode five`, `dabit2` (GF(2^8) Boolean masks). Library reference: `rho_mask.rs: rand_stripe_coord` | `talus_mpc::protocol::masks` (done) |
| Masked opening | **Moved:** `talus-mpc/src/protocol/masked_opening.rs`: `commitment_lanes` (`tags.rs: main`, `coords`), `commitment_share` (step 2, `A·[Y]`), `open_masked_commitment` (step 5, on `checked_open::open_checked`), `MASKED_OPENING_ROUND`. Called by `MemberSteps::prepare` (steps 2 and 5) and, for the test variants, by `networked_party/test_paths.rs: commitment_share` and `open_bprime`. Library reference: `open_b.rs: open_b` | `talus_mpc::protocol::masked_opening` (done) |
| Entry | **Moved:** `talus-mpc/src/protocol/entry.rs: commit_entry` (`tags.rs: main` steps 7a/7b: row, `commit_row` with the salt, leaf gather, `commit_w1_sharing`, echo, `sid_from_commitment`), `entry_context`, `EntryRounds::NETWORKED_RUN`, `ROW_BITS_PER_COORDINATE` (`V5_ROW_BITS`). Called by `talus_mpc::attempt::run` (step 7; the salt is the caller's input, `OnlineSetup::salt`) | `talus_mpc::protocol::entry` (done) |
| Online round 1 | **Moved:** `talus-mpc/src/protocol/online/`: `round1.rs: run` (`tags.rs: main` step 8: request, `preflight`, ledger consumption through `EntryLedger`, reveal, reconstruction and `decode_reconstructed_w1_bits`), `message_digest` (`local_mu`), `Round1Outcome` (the harness's outcome texts); `reveal.rs: RevealSet` (`RevealSet`, `MemberSession` reduced to the tagged path); `messages.rs: SigningRequest`, `RowReveal` (`Req`, `TaggedRowReveal`, the bincode 1 layout). Called by `talus_mpc::attempt::run` (step 8, after the allocator is sealed) with `attempt::MemberLedgers` (durable ledger, then `ConsumedLedger`). Library path: `sign.rs: echo_digest`, `echo_agrees`, `w1_commit.rs: verify_w1_opening` | `talus_mpc::protocol::online::round1` (done) |
| GF(2^8) bridge of `w1` | **Moved:** `talus-mpc/src/protocol/bridge.rs: to_binary` (`tags.rs: main` step 6 after the accept bit, `qbridge`: one Beaver product per bit, the checked opening of `d = x XOR r`, then `r XOR d`; helpers `coordinate_major`, `xor_shares`, `binary_shares`), `DaBits`, `BridgeRounds::NETWORKED_RUN`, on `checked_open::{beaver_products, open_checked}` (the harness's `beaver_q`, `open_packed`). Called by `MemberSteps::prepare` (step 6) with the allocator's daBits and triples | `talus_mpc::protocol::bridge` (done) |
| Online round 2 | **Moved:** `talus-mpc/src/protocol/online/round2.rs: run` (`tags.rs: main` step 9, members: `challenge` = `compute_challenge_hash`, `partial_response` = `compute_partial_response_mpc`, `send_response`; coordinator: `collect`, `receive_responses`), `Round2Outcome` (with `report`, the harness's outcome texts), `Round2Rounds::NETWORKED_RUN`; `messages.rs: PartialResponse` (the bincode 1 `Option<Vec<u32>>`). Called by `talus_mpc::attempt::run` (step 9); `networked_party.rs: round2_report` prints the signature line (`V536-EXPORT`). Library path: `sign.rs: compute_partial_response_mpc` | `talus_mpc::protocol::online::round2` (done) |
| Aggregation | **Moved:** `talus-mpc/src/protocol/online/aggregate.rs: aggregate` (`tags.rs: main` step 9, coordinator branch: `combine` with `add_scaled`, the Lagrange combination of the `z_i`; the bound `gamma1 - beta`; `hints`; `ThresholdSignature::verify`), `AggregateOutcome`. Called by `round2::run` at the coordinator. Library path: `sign.rs: mpc_online_sign` | `talus_mpc::protocol::online::aggregate` (done) |
| Repeat request (one use of an entry) | **Moved:** `talus-mpc/src/protocol/online/repeat.rs: run` (`tags.rs: main` step 10: the coordinator's second request, the ledger's refusal), `RepeatLedger`, `RepeatOutcome`, `RepeatRounds::NETWORKED_RUN`. Called by `networked_party.rs: online_repeat` (step 10, a test step after the driver) with the driver's `attempt::MemberLedgers` (durable ledger, then `ConsumedLedger`); the entry check after a preflight rejection before it stays a test check of the binary | `talus_mpc::protocol::online::repeat` (done) |
| One-use ledger (durable) | **Moved:** `talus-mpc/src/durable_ledger.rs: DurableLedger` (`tags.rs: DurableLedger`, `e2_*`: namespace from party, key context and `Scheme`, strict record parse, lock with token, `create_new` before the write, fail-closed open; the write through a `RecordWriter`, `SyncedWrite`). The binary's `ProbeWriter` gives the `--probe-fault` writers. Opened and used by `talus_mpc::attempt::MemberLedgers` (key context `attempt::key_context`); `networked_party/ledger_probe.rs: ledger_probe` (part of `test_paths`, test builds only) opens it directly. The rules of one use are `nonce_ledger::ConsumedLedger` and the `EntryLedger` / `RepeatLedger` traits of `protocol::online` | `talus_mpc::durable_ledger` (done; storage, outside `protocol`) |
| Signing attempt (step order) | **New driver:** `talus-mpc/src/attempt.rs: run` (`tags.rs: main` steps 1-9 in order; the binary's former `sign`, `online`, `commit`, `open_ledgers`, `online_round1`, `online_round2`): preprocessing through `AttemptSteps::preprocess` (the caller's), the clearance gate, `entry::commit_entry`, the ledgers (`MemberLedgers::open`, `key_context`), the allocator's `seal`, `round1::run`, `round2::run`; `AttemptSteps::before` / `after` at each `Step`. Called by `networked_party.rs: sign` with its `Steps` | `talus_mpc::attempt` (done; outside `protocol`) |
| Committee gate | **New check:** `talus-mpc/src/protocol/committee.rs: check_shape`, `check_analysed_shape` (`n = 2T - 1`), `check_validated(level, n, T)`, `VALIDATED_SHAPES`, `Level`, applied by `Ctx::new` (`Ctx::unvalidated` for tests, feature `unvalidated-params`); `Ctx::require_level` in the level-generic steps. `networked_party.rs: check_committee` applies the same rules before it connects | `talus_mpc::protocol::committee` (done) |
| daBit bucket size per committee | **New rule:** `talus-mpc/src/protocol/bank/bucket_bound.rs: bucket_size` (refill and bridge batches; the frozen harness has the constants `REFILL_G = 206` and `g = 23`), used by `params.rs: BucketParams::refill`, `BucketParams::bridge` | `talus_mpc::protocol::bank` (done) |
| Preprocessing of one attempt (measured configuration) | **New:** `talus-mpc/src/preprocessing.rs: MemberSteps` (`AttemptSteps` of the driver: `generate_bank` with `allocator::sizing::MainBank::plan` and `bank::generate`, `nonce` with `nonce::range_check` on every coefficient, `commitment_share`, `masks` with `masks::full_field_masks` on the allocator, `masked_opening::open_masked_commitment`, `decompose_and_clear`, `bridge`), `Randomness` (OS; a TEST seed expanded per member, attempt and stream only with the feature `test-deterministic`). `prepare` runs the rest. `Options` and `Hooks` (observing public values only: names, report lines, counts), and in test builds `RandomStreams` and `TestHooks` (state changes and observers of secret values; feature `test-deterministic`) and `StepFaults` (feature `fault-injection`); the allocator is read through `allocator_summary`, `allocator_log`, `allocator_sealed` and sealed by the driver (`AttemptSteps::seal_allocator`), let a caller reproduce a recorded run: `networked_party`'s measured path runs it with `PartyStreams`, `PartyHooks` and its fault switches, so the measured preprocessing has one implementation | `talus_mpc::preprocessing` (done; outside `protocol`, since it sequences steps) |
| A committee in one process | **New:** `talus-mpc/src/local.rs: keygen`, `sign`, `attempt`, `check` (one thread per member over `InProcessNetwork`, `attempt::run` with `MemberSteps`, attempts until one signs, FIPS 204 verification). Called by the quick start, `local_sign`, `mpc_bench`, the library goldens and the signing tests (`threshold_kat`, `refresh`) | `talus_mpc::local` (done) |
| Signing set of the online rounds | **New check:** `talus-mpc/src/protocol/online/signing_set.rs: check` (round 1's former `check_signing_set`), applied by `round1::run`, `round2::run`, `aggregate::aggregate` and `repeat::run` | `talus_mpc::protocol::online::signing_set` (done) |

## 4. The library against the frozen harness

Each part of the protocol was moved out of the harness into the library, behind `Transport`
and `FaultInjector`, and is called by the networked binary `networked_party`. Each part is
checked against a verbatim copy of the frozen code by an equivalence test, and the whole binary
against the harness golden; the negative matrix passes against both binaries, and the frozen
binaries are unchanged (`frozen_files`).

| # | Part | Check |
|---|---|---|
| 0 | `net_mesh::Party` implements `Transport`; the transcript recorder is a `Transport` wrapper, `talus_bench::transcript::Recording` | harness golden unchanged (`scripts/check_golden.sh`), since the frozen harness still uses the mesh directly; plus, for the wrapper, a new test that it records the same lines as the built-in recorder on the in-process network |
| 1 | Exact decomposition on shares and the clearance bit (`qe::Eng::{convert, decompose, bcc_f, and_lanes}`) into `protocol::decompose` and `protocol::clearance` | `decompose_equivalence`: the moved code against a verbatim copy of the frozen engine on the same inputs, wire by wire in the clear and reconstructed after runs over `InProcessNetwork` at (5,3), (3,2), (7,4), plus FIPS 204; then `networked_party` reproduces the whole harness golden, conversion rounds (1 400 000 000 ...) included (`library_path_golden_mldsa65_3of5`) |
| 2 | Triple and daBit generation (`gen::gen_bank`, `q_bank`) into `protocol::bank`; the allocator (`Alloc`), the refill rule and the bank sizing into `protocol::allocator` (equivalence: `allocator_equivalence`) | `bank_equivalence`: the library against a verbatim copy of the frozen generator over `InProcessNetwork` at (5,3), payload by payload, plus valid outputs at (7,4) and (3,2); `networked_party` reproduces the whole harness golden, generation rounds (8 000 000 000 000 ...), `gen_bytes` and the allocator summary included |
| 3 | Nonce contributions and the range check (`nonce_check_nq` and helpers) into `protocol::nonce`; nonce fault switches act through `FaultInjector` | `nonce_equivalence`: the library against a verbatim copy of the frozen nonce step over `InProcessNetwork` at (5,3), payload by payload, plus validity at (7,4); `networked_party` reproduces the whole harness golden, nonce rounds and stage bytes included; the nonce cases of the negative matrix pass against both binaries |
| 4a | Full-field masks, `[W] = A[Y]` and the opening of `B'`, entry and online round 1 into `protocol::{masks, masked_opening, entry, online::round1}`; their switches act through `FaultInjector`, and so do the nonce cheats of the test variants `--ncheck masked`, `dp` | `masks_round1_equivalence`: the library against a verbatim copy of the frozen steps over `InProcessNetwork` at (5,3), payload by payload, plus validity at (7,4); `networked_party` reproduces the whole harness golden; the mask, nonce-variant, entry, request and Round-1 cases of the negative matrix pass against both binaries |
| 4b | Online round 2, aggregation and verification, the repeat request and the GF(2^8) bridge of `w1` into `protocol::{online::{round2, aggregate, repeat}, bridge}`; `--qcheat q_dbad` acts through `FaultInjector` (the remaining test variants stay in the binary, `networked_party/test_paths.rs`) | `round2_equivalence`: the library against a verbatim copy of the frozen steps over `InProcessNetwork` at (5,3), payload by payload, plus validity at (7,4) with FIPS 204 verification of the encoded signature; `networked_party` reproduces the whole harness golden (`summary.txt`, all five transcripts, signature, `w1`); the bridge, round-2 and repeat cases of the negative matrix pass against both binaries |

The new binary and the frozen harness produce identical golden files. The salt-carrying
rounds (`EXCLUDED_ROUNDS` and `MASKED_ROUNDS` in `harness_golden.rs`) could be pinned
completely in the new binary by drawing the salt from the profile's random stream, while the
frozen binary keeps its behaviour.

## 5. Checks that guard the code

| Check | Command | Guards |
|---|---|---|
| Frozen files | `cargo test --release -p talus-bench --test frozen_files` | the three paper binaries and `v584/consts.rs` are unchanged below their headers |
| Harness golden | `scripts/check_golden.sh` | the networked protocol, byte for byte, apart from the salt fields: the frozen harness and `networked_party` against the same golden files |
| Decomposition equivalence | `cargo test --release -p talus-bench --test decompose_equivalence` | `protocol::{decompose, clearance}` against the frozen harness's engine and FIPS 204 |
| Bank equivalence | `cargo test --release -p talus-bench --test bank_equivalence` (with `--features fault-injection` also the fault cases) | `protocol::bank` against the frozen harness's generator, message by message |
| Nonce equivalence | `cargo test --release -p talus-bench --test nonce_equivalence` (with `--features fault-injection` also the nine `n_*` cheats) | `protocol::nonce` against the frozen harness's nonce step, message by message; the drift check of the frozen copy and its mutation self-test |
| Masks and round-1 equivalence | `cargo test --release -p talus-bench --test masks_round1_equivalence` (with `--features fault-injection` also the `--qcheat`, entry, request and Round-1 switches) | `protocol::{masks, masked_opening, entry, online::round1}` against the frozen harness's steps 2, 3, 5, 7 and 8, message by message; the drift check of the frozen copy and its mutation self-test |
| Allocator equivalence | `cargo test --release -p talus-bench --test allocator_equivalence` | `protocol::allocator` against the frozen harness's allocator, refill rule, fresh F_q fallback and sizing: sizes over the nonce checks and mask paths, controls, fixtures, an allocation script with every refusal, refill batches, the fallback (library side between five in-process parties); the drift check of the frozen copy and its mutation self-test |
| Bridge, round-2 and repeat equivalence | `cargo test --release -p talus-bench --test round2_equivalence` (with `--features fault-injection` also `--qcheat q_dbad`) | `protocol::{bridge, online::{round2, aggregate, repeat}}` against the frozen harness's step 6 bridge and steps 9 and 10, message by message; validity at (7,4) with FIPS 204 verification of the encoded signature; the drift check of the frozen copy and its mutation self-test |
| Library goldens | `scripts/check_golden.sh --library` | the library's protocol path in one process (`talus_mpc::local`) at ML-DSA-65, `(n, T)` = (3, 2), (5, 3), (9, 5): every attempt's outcome and bytes, the key and the signature |
| Negative matrix | `cargo test --release -p talus-bench --test harness_negative -- --ignored --test-threads 1` (for the library path: `--features fault-injection` and `TALUS_PARTY_BINARY=networked_party`, which runs `networked_party_faults`) | every fault switch is still detected at its stage; honest controls accept; with the feature also `library_fault_points_are_detected` (library path only) |
| Parameter validation | `cargo test --release -p talus-mpc --lib local::` and `protocol::committee` | a committee or level the gate does not admit is refused before any work (the CEF bound of the legacy path: `--features legacy-cef --test legacy_cef_params`) |
| Formatting | `scripts/fmt.sh --check` | every file is rustfmt-formatted, except the frozen files and the verbatim frozen copies, which the script never touches |
| Lints | `cargo clippy --workspace --release --all-targets` | no warning outside the frozen binaries (CI reads the JSON diagnostics) |
| Dependencies | `cargo deny check bans licenses sources` (`deny.toml`), `cargo audit` | licenses, sources and banned crates of every feature's dependencies; known security advisories of `Cargo.lock` |
