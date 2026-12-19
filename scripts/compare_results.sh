#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
#
# Used by the corpus scripts. Checks that each input file has exactly one
# result line ("ok FILE", "<NOTE> FILE: ..." or "REFUSED FILE: ..."), and that
# the refused files are exactly those listed in EXPECTED (# starts a comment).
# NOTE is the word for a file that was not fully checked; such files are
# counted and listed, and are neither accepted nor refused.
#
# Usage: compare_results.sh INPUTS OUTPUT EXPECTED NOTE
set -euo pipefail

inputs=$1 out=$2 expected=$3 note=$4
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

grep -E "^(ok|$note|REFUSED) " "$out" |
    sed -E "s/^(ok|$note|REFUSED) +//; s/: .*$//" | LC_ALL=C sort > "$work/seen" || true
status=0

if ! cmp -s "$inputs" "$work/seen"; then
    echo "some files have no result, or more than one:"
    LC_ALL=C comm -23 "$inputs" <(LC_ALL=C sort -u "$work/seen") | sed 's/^/  no result: /' | head -50
    uniq -d "$work/seen" | sed 's/^/  more than one: /' | head -50
    grep -v -E "^(ok|$note|REFUSED) " "$out" | head -20 || true
    status=1
fi

total=$(wc -l < "$inputs")
ok=$(grep -c '^ok ' "$out" || true)
partial=$(grep -c "^$note " "$out" || true)
grep '^REFUSED ' "$out" | sed -E 's/^REFUSED ([^:]+):.*/\1/' | LC_ALL=C sort > "$work/found" || true
grep -v -E '^(#|$)' "$expected" | LC_ALL=C sort > "$work/wanted" || true

echo "$total files: $ok accepted, $partial not fully checked ($note), $(wc -l < "$work/found") refused"
grep "^$note " "$out" || true
if cmp -s "$work/wanted" "$work/found"; then
    echo "the refusals are exactly those expected"
else
    echo "the refusals differ from those expected:"
    diff "$work/wanted" "$work/found" || true
    grep '^REFUSED ' "$out" || true
    status=1
fi
exit $status
