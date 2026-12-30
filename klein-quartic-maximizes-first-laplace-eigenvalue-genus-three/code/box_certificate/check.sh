#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tree=../../lean/data/box_certificate.txt
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
flags=(-std=c++17 -O3 -fno-fast-math -ffp-contract=off -Wall -Wextra)
cxx="${CXX:-c++}"
"$cxx" "${flags[@]}" replay.cpp -o "$tmp/replay"
"$tmp/replay" "$tree"
reject() {
    if "$tmp/replay" "$tmp/bad" >"$tmp/report" 2>&1; then
        echo "Erroneous acceptance of $1"; exit 1
    fi
    grep -qF "$2" "$tmp/report"
    echo "Rejected $1"
}
echo '12' >"$tmp/bad"
reject 'target claim at root' 'not in target'
echo '14 0 1' >"$tmp/bad"
reject 'unavailable upper row' 'invalid witness'
echo '14 1 1' >"$tmp/bad"
reject 'false dual inequality' 'dual inequality failed'
echo '6 7 8' >"$tmp/bad"
reject 'truncated tree' 'invalid token'
# At the first grouped rejection, keep one valid certificate twice.
# Both inequalities still pass, but the union misses an omitted pair.
awk '$1==13 {print "13 2"; getline; print; print; exit} {print}' "$tree" >"$tmp/bad"
reject 'incomplete case coverage' 'missing case'
if [[ "${1:-}" == "--regenerate" ]]; then
    "$cxx" "${flags[@]}" propose.cpp -o "$tmp/propose"
    "$tmp/propose" > "$tmp/candidate"
    if cmp -s "$tmp/candidate" "$tree"; then
        echo 'Regenerated the certificate byte for byte'
    else
        echo 'Search output differs on this platform. Checking the new tree independently.'
        "$tmp/replay" "$tmp/candidate"
    fi
fi
