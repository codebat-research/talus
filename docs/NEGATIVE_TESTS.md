# Negative-test matrix

Every fault-injection switch of the networked harness, and the library tests that inject a
fault, with the stage at which the fault is detected. The harness part is executed by
`crates/talus-bench/tests/harness_negative.rs`; the library part runs in the normal test suite
(`cargo test --workspace --release`).

```sh
# harness matrix: 53 fault runs and 3 honest controls (56 five-party runs) on localhost,
# about 5 minutes on 3 cores (opt-in)
cargo test --release -p talus-bench --test harness_negative -- --ignored --nocapture --test-threads 1
# one family only
TALUS_NEG_FILTER="nq " cargo test --release -p talus-bench --test harness_negative -- --ignored --nocapture
```

The test asserts, for every party, the exit status and the line that records the outcome. For
two timing-dependent cases it asserts that at least one party reports the detection. Most
switches also have a self-check inside the frozen binary: for the nonce, request, Round-1 and
entry switches the binary itself `ensure!`s the expected outcome and exits non-zero otherwise.

## Harness switches (`e2e_v651_tags`)

All switches require `--profile test-deterministic`. Under `--profile os-model` every one of
them is refused at start-up (`e4_validate_profile`, unit test
`os_profile_rejects_secret_exposing_and_fixed_rng_branches`).

Configurations used:

- **Full**: the measured configuration (`--k 1536 --kn 1280 --ncheck nq --qmask --gate field
  --mask-mode dabit2 --bit-check agg`), `--seed 2 --attempt 0` (an attempt that passes
  clearance and signs).
- **Masked**: test variant `--ncheck masked --k 64 --kn 32 --gate bit --mask-mode five
  --bit-check orig` (party-1 daBit dealer), `--seed 1`.
- **Dp**: test variant `--ncheck dp --k 64 --kn 32 --gate field --mask-mode five --bit-check
  orig`, `--seed 1`.

The values `--kn 32`, `--gate bit`, `--mask-mode five`, `--bit-check orig` are the frozen
harness's defaults. The test gives them explicitly because `networked_party`'s defaults are the
Full configuration's; against `networked_party` the Masked and Dp runs also get `--qmask false`
(the frozen harness takes `--qmask` only as a flag, off by default).

"All" means every party exits 0 and prints the line; "error" means the party exits non-zero
with that error.

### Honest controls (no fault)

The test variants cannot complete an honest signing run in the frozen binary (finding 2), so
the controls run each variant as far as it gets and show that the checks the fault cases rely
on accept honest inputs.

| Case | Config and flags | Outcome |
|---|---|---|
| masked honest (nonce check only) | Masked, `--ncheck-only` | all: `cheat=none ncheck=masked kn=32 NONCE-ACCEPT` |
| dp honest (nonce check only) | Dp, `--ncheck-only` | all: `cheat=none ncheck=dp kn=32 NONCE-ACCEPT` |
| five honest (link and range checks pass) | Masked | frozen harness: all: error `allocator: GF shortage in bank 0 (747 requested, 706 left)`; `networked_party`: all: error `the conversion runs only on F_q masks: run with --qmask` |

The third control needs a word of explanation. In the Masked configuration the harness runs,
in order, the nonce check (step 1b), the mask-link check (3b), the range check of the mask
words (4) and the opening of B' (5), and only then requests GF(2^8) triples for the
conversion (6), where the bank is too small. Each earlier check ends the run with its own
`LINK-*`, `RANGE-*` or `NONCE-*` line or error when it fails, so reaching the shortage at step
6 shows that the link and range checks accepted the honest masks. The Full configuration
signs and needs no separate control.

`networked_party` stops this run at the same point with a different error, by design: it runs
the conversion only on F_q masks (`--qmask`), because the GF(2^8) bit-gate conversion of the
`--mask-mode five` and `dabit2` test variants is not part of the library. Its error comes
right after the opening of B', before
any step-6 message, so it shows the same thing: the nonce check, the link and range checks and
the opening of B' accepted the honest masks. The test states this expectation for that binary
(`Case::library_expect` in `harness_negative.rs`); it is the only case whose expectation
differs between the two binaries.

### Nonce input check (each member's own nonce contribution)

| Switch | Fault (injected by) | Config | Detected at | Outcome |
|---|---|---|---|---|
| `--cheat n_lo` | value -b, below the range (party 5) | Full | `nq_link` | all: `NONCE-REJECT stage=nq_link nonzero_residual_words=[4]` |
| `--cheat n_hi` | value b+1, above the range (party 5) | Full | `nq_range` | all: `NONCE-REJECT stage=nq_range flagged=[(0, 5)]` |
| `--cheat n_wrap` | (q+1)/2 and q-1 (party 5) | Full | `nq_link` | all: `NONCE-REJECT stage=nq_link ...=[4]` |
| `--cheat n_badshare` | one share off the polynomial (party 5) | Full | `nq_resid_open` | all: `NONCE-ABORT ... InconsistentShares(1)` |
| `--cheat n_cancel` | +-(b+1000), cancelling sum (parties 4, 5) | Full | `nq_link` | all: `NONCE-REJECT stage=nq_link ...=[4]` |
| `--cheat n_cancelpoly` | +-777 x^3, cancelling degree-T error (parties 4, 5) | Full | `nq_resid_open` | all: `NONCE-ABORT ... InconsistentShares(4)` |
| `--cheat n_maskmis` | dealt word differs from the nonce (party 5) | Full | `nq_link` | all: `NONCE-REJECT stage=nq_link ...=[4]` |
| `--cheat n_qbit2` | a non-bit (2) in the F_q bit decomposition (party 5) | Full | `nq_bitness` | all: `NONCE-REJECT stage=nq_bitness nonbit_words=[9]` |
| `--cheat n_qbitm1` | a non-bit (-1) in the F_q bit decomposition (party 5) | Full | `nq_bitness` | all: `NONCE-REJECT stage=nq_bitness nonbit_words=[9]` |
| `--cheat n_lo`, `n_hi`, `n_wrap` | as above | Masked | `sigma_range` | all: `NONCE-REJECT stage=sigma_range flagged=[(0, 5)]` |
| `--cheat n_badshare` | as above | Masked | `beta_open` | all: `NONCE-ABORT ... InconsistentShares(1)` |
| `--cheat n_cancel` | as above | Masked | `sigma_range` | all: `NONCE-REJECT ... flagged=[(0, 4), (0, 5)]` |
| `--cheat n_cancelpoly` | as above | Masked | `beta_open` | all: `NONCE-ABORT ... InconsistentShares(4)` |
| `--cheat n_maskmis` | as above | Masked | `nlink_link` | all: `NONCE-REJECT stage=nlink_link ...=[4]` |
| `--cheat n_hi` | as above | Dp | `dp_range` | all: `NONCE-REJECT stage=dp_range flagged=[(0, 5)]` |
| `--cheat n_lo`, `n_wrap`, `n_cancel`, `n_maskmis` | as above | Dp | `dlink_link` | all: `NONCE-REJECT stage=dlink_link ...=[4]` |
| `--cheat n_badshare`, `n_cancelpoly` | as above | Dp | `dlink_residual_open` | all: `NONCE-ABORT ... InconsistentShares(1)` resp. `(4)` |
| `--cheat n_qbit2`, `n_qbitm1` | none: they edit the F_q bit decomposition of the nq check, which the dp variant does not deal | Dp | (no effect) | all: error `nonce cheat n_qbit2 was accepted` resp. `n_qbitm1` (the binary refuses a run in which a nonce switch went undetected) |

### Mask link and range check (`--mask-mode five`, test variant)

| Switch | Fault | Config | Detected at | Outcome |
|---|---|---|---|---|
| `--cheat link` | Boolean word = arithmetic value + alpha (party 5) | Masked | link residual | all: `LINK-REJECT nonzero residual (lane, dealer) = [(0, 5)]` |
| `--cheat nonbit` | a proper sharing of the non-bit 2 (party 5) | Masked | `e_open` | all: `LINK-ABORT stage=e_open ... not in {0,1}` |
| `--cheat badpoly` | Boolean share off the polynomial (party 5) | Masked | `e_open` | all: `LINK-ABORT stage=e_open ... InconsistentShares(1)` |
| `--cheat badarith` | arithmetic share off the polynomial (party 5) | Masked | `residual_open` | all: `LINK-ABORT stage=residual_open ... InconsistentShares(1)` |
| `--cheat cancel` | arithmetic values shifted by +-12345 (parties 4, 5) | Masked | link residual | all: `LINK-REJECT ... = [(0, 4), (0, 5)]` |
| `--cheat cancelpoly` | cancelling degree-T error (parties 4, 5) | Masked | `residual_open` | all: `LINK-ABORT ... InconsistentShares(4)` |
| `--cheat badpoint` | wrong declared evaluation point (party 5) | Masked | `e_open` | parties 1-4: `... declared point != authenticated sender`; party 5: `... this party sent a wrong declared point` |
| `--cheat alias` | word = value + q, an alias of a valid value (party 5) | Masked | range check | all: `RANGE-ABORT flagged (lane, dealer) = [(0, 5)]` |

### Entry, request and Round 1 (Full)

| Switch | Fault | Detected at | Outcome |
|---|---|---|---|
| `--entry-cheat cor_nonbit` | party 3 commits to a row whose reconstruction is a non-bit | Round-1 decoder | parties 1-3: `ROUND1-REJECT decoder=NonBit { index: 0, value: 3 } challenge_computed=false z_sent=false` |
| `--req-cheat msg` | coordinator's request carries another message | preflight, before the ledger | parties 1-3: `PREFLIGHT-REJECT reason=message ... rows_sent=0` |
| `--req-cheat sid` | request carries another session id | preflight | parties 1-3: `PREFLIGHT-REJECT reason=sid ... rows_sent=0` |
| `--req-cheat quorum` | request names quorum {1, 2, 4} | preflight | parties 1-3: `PREFLIGHT-REJECT reason=quorum ... rows_sent=0` |
| `--r1-cheat tag` | party 2's Round-1 reveal carries a wrong (sid, mu) tag | Round-1 reveal check | parties 1, 3: `ROUND1-MISSING-REVEAL missing=[2] rejected=[(2, BadMu)] challenge_computed=false z_sent=false` |
| `--r1-cheat leaf` | party 2's reveal does not match its committed leaf | Round-1 leaf check | parties 1, 3: `ROUND1-LEAF-ABORT sender=2 reason=LeafMismatch(2)` |

In all six cases parties 4 and 5 report `not-in-S`, no challenge is computed and no `z_i` is
sent by an honest member. For the request switches the binary additionally checks that the
entry stays unconsumed (`entry_fresh_after_reject=true`, no durable tombstone).

### Allocator of the generated banks (Full)

| Switch | Fault | Detected at | Outcome |
|---|---|---|---|
| `--alloc-cheat replay` | a phase is marked as already allocated | allocator | all: error `phase 2\|0\|b0\|nq_bitness already allocated (replay refused)` |
| `--alloc-cheat qshort` | F_q triple bank one short | allocator | all: error `F_q triple shortage in bank 0 (6144 requested, 6143 left)` |
| `--alloc-cheat point` | allocator bound to the wrong evaluation point | allocator | each party: error `point i != own point i+1` |
| `--alloc-cheat stale` | allocator bound to the next attempt | allocator | all: error `context (entry 2, attempt 0) != current (2, 1): stale attempt ...` |
| `--alloc-cheat short` | GF(2^8) triple bank one short | **not applicable** | see finding 1 |

### Generator: chunked flights, aggregate bit check, F_q bits (Full)

| Switch | Fault | Detected at | Outcome |
|---|---|---|---|
| `--chunk-cheat dup` (with `--chunk-bytes 65536`) | party 1 re-sends chunk 0 as chunk 1 | chunk reassembly | every party exits with an error; at least one receiver reports `chunk 1 from 1: offset 0 != expected 65536 (duplicate or gap)` |
| `--chunk-cheat trunc` | party 1 drops the last byte of its last chunk | reassembly length check | parties 2-5 exit with `assembled 155184 B != declared 155185 B (truncated)`; party 1 exits with an error or stalls (finding 4) |
| `--agg-fault badd` | one wrong public d in the aggregate check | aggregate residual check | all: error `bit bank not usable: Some("aggregate residual check failed (q false, gf false)")` |
| `--agg-fault zsplit` | wrong Z_q part sent by party 5 to party 1 | aggregate residual check | party 1: `... (q false, gf true)`; others: `bit bank not usable` |
| `--qcheat q_sqbad` | malformed square share (party 5) | `qbit_square_open` | all: error `InconsistentShares(5)` |
| `--qcheat q_dbad` | malformed delta share (party 5) | `qbridge_delta_open` | all: error `InconsistentShares(5)` |
| `--qcheat q_nonsq` | opened square forced to a non-square (all parties) | `qbit_nonsquare` | all: error `opened square is not a square mod q (abort)` |
| `--qcheat q_s0` | branch fixture: forces the zero-square retry | (not a fault) | run signs; `qbits_r0[... zero_retries=1,retry_passes=1]` |
| `--qcheat q_mref` | branch fixture: sends one coordinate to the refill path | (not a fault) | run signs; `qmask_rounds=2` |

### `networked_party` (the binary built on the library)

`networked_party` has the deterministic test profile (`--profile test-deterministic`) only in a
build with the TEST-ONLY feature `test-deterministic`; the feature `fault-injection` enables it,
so `networked_party_faults` and the matrix below run under it. A default build accepts only
`--profile os-model`, which refuses every switch of this matrix.

`networked_party` takes the same switches, except those of the steps that run in
`talus-mpc` (`--cheat n_*` in the nonce step and its test variants, `--chunk-cheat` and
`--agg-fault` in bank generation, `--qcheat q_sqbad`, `q_nonsq`, `q_s0`, `q_mref` in the masks,
`--qcheat q_dbad` in the GF(2^8) bridge, `--entry-cheat`, `--req-cheat` and `--r1-cheat` in the
entry and online round 1): they act
through the library's `FaultInjector` and exist only in the test binary `networked_party_faults`, the same
pipeline built only with the `talus-bench` feature `fault-injection` (`required-features`).
`networked_party` refuses them in every build. It also refuses, before it connects, the nonce
checks that give no checked nonce (`--ncheck masked | dp`, `--kn` below 1280), so the Masked and
Dp cases end at that refusal in a build without the feature. With the feature,
`TALUS_PARTY_BINARY=networked_party` runs the cases against `networked_party_faults`. The expectations above hold for both
binaries, except `five honest`, which has its own expectation for the library binary (see
"Honest controls"):

```sh
TALUS_PARTY_BINARY=networked_party TALUS_NEG_FILTER="agg"   cargo test --release -p talus-bench --features fault-injection --test harness_negative -- --ignored --nocapture --test-threads 1
```

One case exists only on the library path (`library_fault_points_are_detected`, with the
feature, against `networked_party_faults`):

| Switch | Fault | Detected at | Outcome |
|---|---|---|---|
| `--conversion-fault skew` | party 5 adds 1 to the first share it sends in each checked opening of the step-6 decomposition and clearance circuit (`FaultPoint::ConversionOpening`) | first checked opening of the circuit (round 1 400 000 000) | all: error `checked opening failed at round 1400000000` |

Round 2 and aggregation have no harness switch. The library's unit test
`protocol::online::tests::a_wrong_response_gives_no_valid_signature` has party 2 send a partial
response with one bit flipped (`FaultPoint::Round2Response`); the coordinator then produces no
valid signature. The networked cases that run through round 2, aggregation and the repeat
request are the signing runs (`alloc short`, `q q_s0`, `q q_mref`: party 1 `SIGNED
fips_verify=true`, parties 2 and 3 `ROUND2-SENT`) and the entry, request and Round-1 cases
(round 2 is skipped or ends without responses, and the repeat request is refused).

### Ledger probe (`--ledger-probe`, `--probe-fault`)

`--probe-fault persist-fail | kill-mid-write | kill-after-commit` acts on the durable one-use
ledger in a single process, without the mesh. It is covered by the binary's unit tests
`g1`-`g7` (`cargo test -p talus-bench --bin e2e_v651_tags`): replay after reopen, quorum and
namespace separation, malformed or torn records fail closed, lock contention and stale locks,
a persist failure sends no row and blocks the entry, record strictness. On `networked_party`
the ledger is `talus_mpc::durable_ledger`, whose unit tests are the same `g1`-`g7` (the persist
failure through a failing `RecordWriter`); the binary's `ProbeWriter` gives the three
`--probe-fault` writers. In `networked_party` the probe and `ProbeWriter` are in
`networked_party/ledger_probe.rs`, part of `test_paths`: only a build with the feature
`test-deterministic` has them, and a default build refuses `--ledger-probe`.

### Findings

1. **`--alloc-cheat short` is inert in the measured configuration.** It truncates the GF(2^8)
   triple bank, which the Full configuration does not use (`alloc=[... b0:gf=0/0 ...]`):
   `truncate(n_gf - 1)` with `n_gf = 0` wraps in release builds and truncates nothing, so the
   run signs. The test records this (`alloc short (inert ...)` expects a signed run) rather than
   claiming a detection. The shortage refusal itself is exercised by the binary's built-in
   allocator control (`alloc_controls[... shortage=true ...]`, checked in every run's golden
   line). In a debug build the subtraction is expected to panic instead (overflow check); not run here.
   On `networked_party` the switch is the library fixture `Fixture::TruncateGf` of
   `protocol::allocator::fixtures`, which keeps `planned - 1` triples with an explicit wrapping
   subtraction, so it is inert in every build profile; the unit tests of the allocator and
   `allocator_equivalence` check each fixture's refusal directly.
2. **The test variants `--ncheck masked` and `--ncheck dp` do not complete an honest run in the
   frozen binary.** With the default `--k 16`, the masked link check takes 23-bit words from a
   daBit bank sized for 18-bit words (`daBit shortage ... 3680 requested, 3616 left`); with
   `--k 64` the masked variant gets through the checks but stops later at a GF(2^8) triple
   shortage. The dp variant with bit gates fails its range check on an ill-typed opening.
   Every fault above is detected before those points, and the detections match the binary's
   own expected-outcome table. The honest controls above run each variant up to the point it
   reaches: the nonce checks with `--ncheck-only`, and the mask-link and range checks up to
   the shortage at step 6. The measured configuration (Full) is not affected.
3. **`--chunk-cheat dup` needs more than one chunk.** With the default 4 MiB chunks every
   flight fits in one chunk and the switch has no effect; the test uses `--chunk-bytes 65536`.
4. **After `--chunk-cheat trunc`, party 1 waits for 300 s.** Parties 2-5 detect the
   truncation and exit at once. Party 1, which injected the fault, then waits in
   `recv_round` for their next message. The mesh's reader task ends when a peer closes its
   link, but a waiting receiver is not told, so party 1 gives up only at the harness's round
   timeout, which the frozen binary fixes at 300 s (`set_round_timeout(Some(300 s))`; there is
   no flag to change it). The test therefore stops this run 60 s after the first party fails
   (`TALUS_NEG_SETTLE_SECS`) and accepts party 1 either exiting with an error or being still
   blocked. This keeps the matrix at about 5 minutes. Reporting a closed link to a waiting
   receiver is a transport change; it belongs in a `Transport` implementation
   (`docs/ARCHITECTURE.md`), not in the frozen binary.

## Library and unit tests that inject a fault

These run in `cargo test --workspace --release` (CI step `test`).

| Test | Fault | Detected at |
|---|---|---|
| `talus-mpc` `preprocess::binding_discards_a_tampered_candidate_before_pooling` | tampered committee nonce sharing | committee binding, before decomposition/CEF |
| `preprocess::committee_binding_rejects_faults_at_the_handoff` | faults at the nonce-DKG handoff | committee binding |
| `preprocess::preprocess_rejects_a_tampered_quorum_share`, `p110b_rejects_inconsistent_quorum_share_directly` | quorum share differs from the verified committee sharing | quorum-share derivation |
| `preprocess::decomp_binding_rejects_consistent_but_wrong_decomposition` | wrong high/low split | decomposition binding |
| `preprocess::preprocess_entry_rejects_deficient_container_without_panic`, `validate_pooled_structure_rejects_bad_shapes` | malformed containers | structural validation |
| `bounded_nonce::binding_rejects_out_of_box`, `binding_rejects_edabit_vs_nonce_mismatch`, `binding_catches_far_alias_range_check_misses`, `binding_entry_rejects_bad_committee` | nonce out of range, edaBit mismatch, far alias, bad committee | bounded-nonce binding |
| `cef::cef_rejects_out_of_range_public_params` | committee/alpha/q out of the CEF range | CEF parameter check |
| `cef_adder::a_corrupt_carry_and_is_detected` | corrupt carry AND | checked opening |
| `cef_and::corrupt_opening_share_is_detected_and_blamed`, `bopen_checked_blames_a_corrupt_share_in_the_first_t`, `bopen_bit_accepts_bits_rejects_non_bit_secret_and_keeps_inconsistency_distinct`, `bopen_bit_on_polynomial_resend_and_gate_level_rejection` | corrupt Boolean shares, non-bit secrets | checked Boolean opening |
| `dkg::open_checked_detects_corrupt_share`, `open_checked_blames_a_corrupt_share_in_the_first_t` | corrupt F_q share | checked opening |
| `mpc::open_checked_accepts_consistent_and_aborts_on_tamper`, `open_checked_rejects_dup_missing_and_zero_id`, `open_checked_rejects_field_aliased_or_zero_ids` | tampered, duplicate, missing or aliased ids | checked opening |
| `open_b::corrupt_share_is_detected_and_blamed`, `missing_party_share_is_blamed_not_panicked` | corrupt or missing share of B | open B |
| `sign::echo_catches_equivocation_that_com_check_alone_misses` | coordinator equivocation in Round 1 | echo digest |
| `w1_commit::noncanonical_alias_rejected` | non-canonical w1 alias | w1 commitment |
| `w1_sharing_commit::equivocated_row_is_caught`, `wrong_opening_is_caught` | equivocated row, wrong opening | row commitment |
| `w1_subset_verify::rejections` | subset verification failures | Round-1 subset verification |
| `w1_row_decode::rejects_every_non_bit_byte`, `rejects_nonzero_padding_and_out_of_range`, `rejects_wrong_shapes` | malformed reconstructed rows | Round-1 decoder |
| `nonce_ledger::ledger_blocks_nonce_reuse_and_enforces_cap`, `sid_derived_from_own_nonce_makes_reuse_a_replay`, `persist_failure_rejects_and_does_not_consume` | nonce reuse, cap, persist failure | nonce ledger (before any `z_i`) |
| `blame::escape_is_impossible_signed_malformed_is_attributed`, `framing_an_honest_party_fails` | malformed signed message, framing attempt | blame |
| `boolean::and_rejects_insufficient_parties`, `mpc::mul_rejects_insufficient_parties` | too few parties | gate entry |
| `legacy_cef_params` (tests/, feature `legacy-cef`) | unsupported (n, T) on the legacy CEF path | up-front parameter check |
| `talus-core` `types::test_sig_decode_rejects_*`, `test_pk_decode_rejects_bad_length` | malformed signature or key encodings | FIPS 204 decoding |
| `talus-mpc` `protocol::clearance::tests::a_share_off_the_polynomial_aborts_every_party`, `a_fault_in_a_later_opening_aborts_at_that_opening` | a share off the polynomial in the first, a middle, the first AND-tree and the accept-bit opening of the decomposition and clearance circuit | the checked opening of that round |
| `talus-mpc` `protocol::bank::tests::the_checks_catch_the_faults` | duplicated or truncated claim chunk, wrong relation bit (aggregate and per-witness modes), split aggregate value | chunk reassembly, aggregate check, residual check, VALID |
| `talus-bench` `bank_equivalence::faults::faults_are_detected_as_in_the_frozen_generator` (feature `fault-injection`) | the frozen switches `dup`, `trunc`, `badd`, `zsplit` and the library injectors for them | same parties, same detection text in both generators |
| `talus-mpc` `protocol::nonce::tests::{out_of_range_contributions_are_flagged, unlinked_bits_and_non_bits_are_rejected, a_share_off_the_polynomial_aborts_at_the_residue_opening}` | contribution above or below the range, unlinked bit, non-bits with the right weighted sum, a share off the polynomial | comparator flags, link residue, bitness residue, the residue opening |
| `talus-mpc` `protocol::bridge::tests::a_wrong_share_of_d_aborts_every_party` | party 5's share of `d` off the polynomial | the bridge's opening of `d` |
| `talus-mpc` `protocol::online::tests::a_wrong_response_gives_no_valid_signature`, `a_member_without_w1_leaves_the_coordinator_without_a_signature`, `the_repeat_request_is_refused_as_a_replay` | a changed partial response, a member without `w1`, a second request for a consumed entry | aggregation (no valid signature), the coordinator's collection, the one-use ledger |
| `talus-bench` `round2_equivalence::faults::q_dbad_is_detected_as_in_the_frozen_code` (feature `fault-injection`) | the frozen switch `q_dbad` and the library injector for it | the same error at every party in both |
| `talus-bench` `nonce_equivalence::faults::cheats_are_detected_as_in_the_frozen_code` (feature `fault-injection`) | the frozen switches `n_lo`, `n_hi`, `n_wrap`, `n_badshare`, `n_cancel`, `n_cancelpoly`, `n_maskmis`, `n_qbit2`, `n_qbitm1` and the library injectors for them | same payloads and the same detection at every party in both |
| `talus-core` `cef::cef_combine_rejects_a_share_from_outside_the_signing_set`, `cef_combine_rejects_duplicate_ids`, `sharing::shamir::reconstruct_rejects_zero_and_duplicate_ids` | foreign or duplicate ids | reconstruction |
| `talus-bench` `net_vss::networked_vss_open_detects_a_corrupt_broadcast`, `blame_names_the_corrupt_party` | corrupt VSS broadcast | networked checked open |
| `net_and_batch::batched_and_rejects_before_dependent_layer`, `batch_domain_rejections_are_local`; `net_cef_batch::cef_batch_preflight_rejects_locally` | malformed batched inputs | local preflight |
| `tests/mesh_binding.rs::mesh_bound_honest_and_attacks` | wrong claimed id, unknown fingerprint and other certificate attacks | mTLS mesh bring-up |
| `tests/party_identity.rs::impersonating_signer_is_rejected` | impersonated signer | identity check |
| `tests/input_guard.rs::local_input_guards`, `tests/startup_guards.rs` | bad local inputs, id out of range, incomplete roster | start-up guards |
| `net_config::rejects_dishonest_majority`, `rejects_missing_peer_and_bad_address` | invalid deployment config | config load |
| `e2e_v651_tags` unit tests `b_rejections_before_challenge`, `f_leaf_mismatch_ends_session`, `g1`-`g7` | Round-1 rejections, leaf mismatch, ledger faults | before the challenge / ledger |
