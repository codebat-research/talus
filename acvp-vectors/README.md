# ACVP Test Vectors

Source: the JSON test vectors of the [NIST ACVP-Server](https://github.com/usnistgov/ACVP-Server/)
for ML-DSA (FIPS 204): vector set `vsId` 42, revision `FIPS204`, algorithms `keyGen`, `sigGen` and
`sigVer`. Each directory holds the server's `prompt.json` and `expectedResults.json`.

As works of the United States Government, these test vectors are not subject to copyright
protection within the United States (17 U.S.C. 105); they are in the public domain there.

## What the files contain

| Algorithm | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 | Total |
|---|---|---|---|---|
| keyGen | 25 | 25 | 25 | 75 |
| sigGen (8 groups of 15 per level: internal/external, deterministic/randomised, pure/pre-hash) | 120 | 120 | 120 | 360 |
| sigVer (4 groups of 15 per level: internal/external, pure/pre-hash) | 60 | 60 | 60 | 180 |
| **All** | 205 | 205 | 205 | **615** |

## What the test checks

`crates/talus-core/tests/acvp.rs` checks a subset of 255 cases byte for byte:

| Test | Cases used per level | Total |
|---|---|---|
| keyGen | all 25 | 75 |
| sigGen, internal interface, deterministic signing | 30 | 90 |
| sigVer, internal interface | 30 | 90 |

The other groups (external interface, pre-hash, randomised signing) are in the files but are not
exercised. The test fails if the vector files are missing, if any exercised case fails, or if no
case of an algorithm is exercised.
