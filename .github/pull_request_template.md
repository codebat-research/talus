<!--
Security vulnerabilities: do not open a public pull request. Email talus@codebat.ai
(see SECURITY.md).
-->

**What this changes and why**

**Checks**

- [ ] `cargo clippy --workspace --release`
- [ ] `cargo test --workspace --release` (or at least `cargo test-fast`)
- [ ] Protocol or cryptographic changes are described, with the paper section they affect
- [ ] No change to domain-separation tags or to output labels that scripts parse, unless
      that is the point of the change and it is stated above
