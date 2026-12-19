#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
#
# Checks every .rt file in a Rattle checkout, with the AnTT in it, and compares
# the refused ones with tests/corpus_refusals.txt. Rattle's own sources must
# all be accepted; the files listed there are Rattle's tests of errors. Every
# file must get exactly one result, so a batch that crashed is caught. Files
# whose AnTT was only partly checked (imported syntax) are counted apart and
# don't count as accepted.
#
# Usage: scripts/check_corpus.sh PATH/TO/rattle-checkout [JOBS]
set -euo pipefail

checkout=${1:?usage: scripts/check_corpus.sh PATH/TO/rattle-checkout [JOBS]}
jobs=${2:-$(nproc 2>/dev/null || echo 2)}
here=$(cd "$(dirname "$0")/.." && pwd)
checker="$here/scripts/maraca_check.pl"
expected="$here/tests/corpus_refusals.txt"

cd "$checkout"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

find rattle -name '*.rt' | LC_ALL=C sort > "$work/inputs"
# maraca_check exits 1 when it refuses a file, so xargs' status is not used:
# the results are checked one by one below.
tr '\n' '\0' < "$work/inputs" |
    xargs -0 -P "$jobs" -n 200 swipl "$checker" > "$work/out" || true

"$here/scripts/compare_results.sh" "$work/inputs" "$work/out" "$expected" PARTIAL
