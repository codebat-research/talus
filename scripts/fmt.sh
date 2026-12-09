#!/usr/bin/env bash
# Formats every Rust file of the workspace with rustfmt, except the files that must stay
# byte-identical. With --check, only checks (exit 1 on a difference); CI runs that.
#
# Use this instead of `cargo fmt`, which would also format the frozen files.
#
# Never formatted:
# - the frozen files listed in tests/frozen_hashes.txt (the paper's measured binaries and
#   v584/consts.rs; crates/talus-bench/tests/frozen_files.rs checks their hashes);
# - the verbatim copies of frozen code in crates/talus-bench/tests/frozen_*/ (the equivalence
#   tests compare their BEGIN/END blocks with the frozen source). Their `mod` declarations
#   carry #[rustfmt::skip], so rustfmt does not reach them from the test files either.
# The constant tables of crates/talus-mpc/src/protocol/bank/tower.rs, which a test compares
# line by line with v584/consts.rs, carry #[rustfmt::skip] themselves.
#
# Usage: scripts/fmt.sh [--check]
set -euo pipefail
cd "$(dirname "$0")/.."

mode=()
if [[ "${1:-}" == "--check" ]]; then
    mode=(--check)
elif [[ $# -gt 0 ]]; then
    echo "usage: scripts/fmt.sh [--check]" >&2
    exit 2
fi

frozen=$(grep -v '^#' tests/frozen_hashes.txt | awk 'NF == 3 { print $3 }')
if [[ -z "$frozen" ]]; then
    echo "fmt.sh: no frozen files listed in tests/frozen_hashes.txt" >&2
    exit 1
fi

files=()
while IFS= read -r file; do
    case "$file" in
        crates/talus-bench/tests/frozen_*/*) continue ;;
    esac
    if grep -qxF "$file" <<<"$frozen"; then
        continue
    fi
    files+=("$file")
done < <(git ls-files '*.rs')

echo "fmt.sh: ${#files[@]} files (frozen files and frozen copies skipped)"
rustfmt --edition 2021 "${mode[@]}" "${files[@]}"
