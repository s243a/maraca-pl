#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
#
# Checks every .antt file in a Rattle checkout's rattle/ folder. All of them
# must be accepted, apart from files that bring imported syntax, which are
# skipped.
#
# Usage: scripts/check_antt_corpus.sh PATH/TO/rattle-checkout [JOBS]
set -euo pipefail

checkout=${1:?usage: scripts/check_antt_corpus.sh PATH/TO/rattle-checkout [JOBS]}
jobs=${2:-$(nproc 2>/dev/null || echo 2)}
here=$(cd "$(dirname "$0")/.." && pwd)
checker="$here/scripts/antt_check.pl"

cd "$checkout"
out=$(mktemp)
trap 'rm -f "$out"' EXIT

# antt_check exits 1 when it refuses a file, so xargs' status is not used.
find rattle -name '*.antt' -print0 | sort -z |
    xargs -0 -P "$jobs" -n 200 swipl "$checker" > "$out" || true

total=$(grep -c -E '^(ok|SKIPPED|REFUSED) ' "$out" || true)
skipped=$(grep -c '^SKIPPED ' "$out" || true)
refused=$(grep -c '^REFUSED ' "$out" || true)
echo "checked $total files, skipped $skipped, refused $refused"
if [ "$refused" -ne 0 ] || [ "$total" -eq 0 ]; then
    grep '^REFUSED ' "$out" || true
    exit 1
fi
