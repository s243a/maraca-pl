#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
#
# Checks every .rt file in a Rattle checkout and compares the refused ones with
# tests/corpus_refusals.txt. Rattle's own sources must all be accepted; the
# files listed there are Rattle's tests of syntax errors.
#
# Usage: scripts/check_corpus.sh PATH/TO/rattle-checkout [JOBS]
set -euo pipefail

checkout=${1:?usage: scripts/check_corpus.sh PATH/TO/rattle-checkout [JOBS]}
jobs=${2:-$(nproc 2>/dev/null || echo 2)}
here=$(cd "$(dirname "$0")/.." && pwd)
checker="$here/scripts/maraca_check.pl"
expected="$here/tests/corpus_refusals.txt"

cd "$checkout"
out=$(mktemp)
trap 'rm -f "$out"' EXIT

# maraca_check exits 1 when it refuses a file, so xargs' status is not used.
find rattle -name '*.rt' -print0 | sort -z |
    xargs -0 -P "$jobs" -n 200 swipl "$checker" > "$out" || true

total=$(grep -c -E '^(ok|REFUSED) ' "$out" || true)
found=$(grep '^REFUSED ' "$out" | sed -E 's/^REFUSED ([^:]+):.*/\1/' | sort)
wanted=$(grep -v -E '^(#|$)' "$expected" | sort)

echo "checked $total files, refused $(printf '%s\n' "$found" | grep -c . || true)"
if [ "$found" == "$wanted" ]; then
    echo "the refusals are exactly those in tests/corpus_refusals.txt"
else
    echo "the refusals differ from tests/corpus_refusals.txt:"
    diff <(printf '%s\n' "$wanted") <(printf '%s\n' "$found") || true
    grep '^REFUSED ' "$out" || true
    exit 1
fi
