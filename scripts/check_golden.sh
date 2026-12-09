#!/usr/bin/env sh
# Golden-transcript checks. POSIX sh; on Windows use Git Bash.
#
#   scripts/check_golden.sh              # frozen harness and networked_party, 3-of-5, ML-DSA-65 (about 2-4 min)
#   scripts/check_golden.sh --library    # library goldens, protocol path in one process, ML-DSA-65 (3,2) (5,3) (9,5)
#   scripts/check_golden.sh --all        # both
#   scripts/check_golden.sh --record     # rewrite the selected golden files (review the diff!)
#
# Environment: JOBS (cargo -j, default 3), RAYON_NUM_THREADS (default 3),
# TOKIO_WORKER_THREADS (default 3), TALUS_GOLDEN_RETRIES (default 3, transient mesh failures
# only), TALUS_GOLDEN_PORT_BASE (default: the first five bindable ports in 47000..48900, which
# skips busy ports and Windows excluded ranges; if set, each retry adds 10 and the value must
# avoid `netsh interface ipv4 show excludedportrange protocol=tcp`).
#
# The harness negative-test matrix (docs/NEGATIVE_TESTS.md) is a separate opt-in test:
#   cargo test --release -p talus-bench --test harness_negative -- --ignored --nocapture
#
# Exit status: 0 all goldens match, non-zero otherwise (cargo test's status).

set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"

JOBS=${JOBS:-3}
export RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-3}
export TOKIO_WORKER_THREADS=${TOKIO_WORKER_THREADS:-3}

harness=1
library=0
for arg in "$@"; do
    case "$arg" in
        --library) harness=0; library=1 ;;
        --all) harness=1; library=1 ;;
        --record) export TALUS_GOLDEN_RECORD=1 ;;
        -h|--help) sed -n '2,15p' "$0"; exit 0 ;;
        *) echo "unknown option: $arg" >&2; exit 2 ;;
    esac
done

if [ "$harness" -eq 1 ]; then
    echo "== harness golden (e2e_v651_tags and networked_party, ML-DSA-65, 3-of-5, test-deterministic, seed 2)"
    # The raw-transcript feature lets the recorder write the raw payloads the test compares.
    cargo test --release --locked -j "$JOBS" -p talus-bench --features raw-transcript \
        --test harness_golden -- --ignored --nocapture --test-threads 1
fi
if [ "$library" -eq 1 ]; then
    echo "== library goldens (talus-mpc protocol path, ML-DSA-65, (n, T) = (3,2) (5,3) (9,5))"
    cargo test --release --locked -j "$JOBS" -p talus-mpc --test library_golden -- \
        --ignored --nocapture --test-threads 1
fi
echo "== goldens match"
