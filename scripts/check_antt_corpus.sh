#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
#
# Checks every .antt file in a Rattle checkout's rattle/ folder. All of them
# must be accepted. Every file must get exactly one result, so a batch that
# crashed is caught. Files that bring imported syntax are skipped, counted
# apart, and don't count as accepted.
#
# Usage: scripts/check_antt_corpus.sh PATH/TO/rattle-checkout [JOBS]
set -euo pipefail

checkout=${1:?usage: scripts/check_antt_corpus.sh PATH/TO/rattle-checkout [JOBS]}
jobs=${2:-$(nproc 2>/dev/null || echo 2)}
here=$(cd "$(dirname "$0")/.." && pwd)
checker="$here/scripts/antt_check.pl"

cd "$checkout"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

find rattle -name '*.antt' | LC_ALL=C sort > "$work/inputs"
# antt_check exits 1 when it refuses a file, so xargs' status is not used:
# the results are checked one by one below.
tr '\n' '\0' < "$work/inputs" |
    xargs -0 -P "$jobs" -n 200 swipl "$checker" > "$work/out" || true

: > "$work/none_expected"
"$here/scripts/compare_results.sh" "$work/inputs" "$work/out" "$work/none_expected" SKIPPED
