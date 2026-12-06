# Security Policy

TALUS is a research prototype. It has not been independently audited and is not for
production use. Its security rests on the assumptions and limits listed in the README
(section "Limits").

## Reporting a problem

Please report suspected vulnerabilities privately, not in a public issue.

Contact: **talus@codebat.ai**

Include the affected crate and file, a description, and a proof of concept if you have one.
We will acknowledge the report and discuss a fix and disclosure timeline with you.

## In scope

- Attacks on the protocol as implemented in `talus-core` and `talus-mpc` (forgery, key or
  share recovery, nonce reuse), within the model stated in the paper. `talus-core` and
  `talus-mpc` simulate all parties in one process and are partly semi-honest (README,
  "Limits"). The checks against misbehaving parties are in the networked harness in
  `talus-bench`.
- Deviations between this code and the paper's construction.
- Mistakes in the ML-DSA building blocks (FIPS 204 encodings, sampling, verification).

## Out of scope

- Anything the README lists as test-only: the fixed test signing key, the publicly derivable
  test identities, and the throw-away test PKI.
- Attacks outside the paper's model (dishonest majority, adaptive corruption, identification
  of aborting parties, side channels). Reports about these are still welcome as information.
