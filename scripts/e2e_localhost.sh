#!/usr/bin/env sh
# Run the networked ML-DSA-65 end-to-end harness (e2e_v651_tags) on localhost: five party
# processes over a throw-away mTLS PKI, retrying --attempt 0, 1, 2, ... until party 1
# reports SIGNED fips_verify=true. This is the manual loop from README.md
# ("Running the end-to-end harness"), automated. POSIX sh; on Windows use Git Bash.
#
#   scripts/e2e_localhost.sh                 # defaults below
#   MAX_ATTEMPTS=20 PORT_BASE=48000 scripts/e2e_localhost.sh
#   scripts/e2e_localhost.sh --flight-delay-ms 5   # extra args go to every party
#
# Environment: MAX_ATTEMPTS (default 10), PORT_BASE (47000), SEED (1),
# MSG ("hello TALUS"), WORK_DIR (default: a new temporary directory; must not
# contain a fixture/ directory yet).
#
# TEST ONLY: the harness signs under a fixed, publicly derivable test key and uses a
# throw-away PKI; see "Test-only parts" in README.md.
#
# Exit status: 0 signed and verified, 1 no signature within MAX_ATTEMPTS, 2 setup or
# party failure.

set -u

MAX_ATTEMPTS=${MAX_ATTEMPTS:-10}
PORT_BASE=${PORT_BASE:-47000}
SEED=${SEED:-1}
MSG=${MSG:-hello TALUS}
N=5

ROOT=$(cd "$(dirname "$0")/.." && pwd)
WORK=${WORK_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/talus-e2e.XXXXXX")} || exit 2
mkdir -p "$WORK" || exit 2

echo "== build"
(cd "$ROOT" && cargo build --release -p talus-bench --bin e2e_v651_tags --bin gen_bound_fixture_v441) || exit 2

BIN="$ROOT/target/release"
EXE=""
[ -f "$BIN/e2e_v651_tags.exe" ] && EXE=".exe"

# Work with relative paths inside $WORK so native Windows binaries see plain paths.
cd "$WORK" || exit 2
echo "== work dir: $WORK"

echo "== test PKI and committee config (ports from $PORT_BASE)"
"$BIN/gen_bound_fixture_v441$EXE" fixture "$PORT_BASE" "$N" || exit 2
printf '%s' "$MSG" > msg.txt
PIN=$(cat fixture/pin65.txt) || exit 2

party_line() { grep -h 'V535 PARTY' "$1" 2>/dev/null | tail -n 1; }

attempt=0
while [ "$attempt" -lt "$MAX_ATTEMPTS" ]; do
    echo "== attempt $attempt"
    mkdir -p "logs/a$attempt"
    pids=""
    i=1
    while [ "$i" -le "$N" ]; do
        "$BIN/e2e_v651_tags$EXE" --profile os-model \
            --config fixture/talus65.toml --config-sha3 "$PIN" \
            --id "$i" --certs-dir "fixture/p$i" \
            --k 1536 --kn 1280 --ncheck nq --qmask --gate field --mask-mode dabit2 --bit-check agg \
            --msg-file msg.txt --ledger-dir "ledger/p$i" \
            --seed "$SEED" --attempt "$attempt" "$@" > "logs/a$attempt/party$i.log" 2>&1 &
        pids="$pids $!"
        i=$((i + 1))
    done
    failed=0
    for pid in $pids; do
        wait "$pid" || failed=1
    done

    i=1
    while [ "$i" -le "$N" ]; do
        line=$(party_line "logs/a$attempt/party$i.log")
        if [ -z "$line" ]; then
            echo "   party $i: no result line; last log lines:"
            tail -n 5 "logs/a$attempt/party$i.log" | sed 's/^/      /'
            failed=1
        else
            case "$line" in
                *ATTEMPT-REJECT*) out="ATTEMPT-REJECT (clearance bit 0)" ;;
                *outcome=\[*) out=$(printf '%s\n' "$line" | sed -n 's/.*outcome=\[\([^]]*\)\].*/\1/p') ;;
                *) out="(unrecognised)" ;;
            esac
            echo "   party $i: $out"
        fi
        i=$((i + 1))
    done
    if [ "$failed" -ne 0 ]; then
        echo "FAILED: a party exited with an error in attempt $attempt (logs in $WORK/logs/a$attempt)"
        exit 2
    fi

    p1=$(party_line "logs/a$attempt/party1.log")
    prep=$(printf '%s\n' "$p1" | sed -n 's/.* prep_ms=\([^ ]*\) prep_bytes=\([^ ]*\).*/prep_ms=\1 prep_bytes=\2/p')
    echo "   party 1: $prep"
    case "$p1" in
        *"SIGNED fips_verify=true"*)
            echo "== signed in attempt $attempt ($((attempt + 1)) attempt(s)); party 1 verified the signature"
            grep -h 'V536-EXPORT' logs/a$attempt/party1.log > export.txt 2>/dev/null &&
                echo "   FIPS 204 public key, signature and message: $WORK/export.txt"
            exit 0
            ;;
    esac
    attempt=$((attempt + 1))
done

echo "== no signature within $MAX_ATTEMPTS attempt(s) (logs in $WORK/logs)"
exit 1
