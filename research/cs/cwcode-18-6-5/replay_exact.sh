#!/usr/bin/env bash
# Reproduce exact exhaustive reduction and search, in a fresh output directory.
# Needs Python 3 (stdlib only), GNU C++17, and bash. No network or Lean.
# Do not run over the original research directory or active pipeline.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
out="${1:?Supply a new output directory}"
mkdir "$out"
out="$(cd "$out" && pwd)"
cd "$out"
for f in canonical_pair.py canonical_star.py link_enum.py independent_links.py link_quotient.py link_iso.py pair_flags.py glue_quotient.cpp glue_filter.cpp glue_point_bound.cpp glue_branch.cpp glue_third_production.cpp glue_third_cover.cpp glue_third_hybrid.cpp published69.txt audit_clique.cpp; do cp "$src/$f" .; done
python3 -S - <<'PY'
import itertools
w=[int(s,2) for s in open('published69.txt')]
assert len(w)==len(set(w))==69 and all(x.bit_count()==5 and 0<=x<2**18 for x in w)
assert all((a&b).bit_count()<=2 for a,b in itertools.combinations(w,2))
print('Published 69-word witness verified')
PY
# No search cutoff in the central-link enumeration.
python3 -S link_enum.py 0 | tee link-enum.log
python3 -S independent_links.py | tee independent-links.log
python3 -S link_quotient.py | tee link-quotient.log
python3 -S link_iso.py | tee link-iso.log
python3 -S pair_flags.py | tee pair-flags.log
for f in glue_quotient glue_filter glue_point_bound glue_branch glue_third_production glue_third_cover glue_third_hybrid audit_clique; do g++ -O3 -std=c++17 "$f.cpp" -o "$f"; done
./audit_clique | tee audit-clique.log
./glue_quotient | tee glue-quotient.log
./glue_filter 2>&1 | tee glue-filter.log
(time ./glue_point_bound 1 0 10000) 2>&1 | tee glue-point-full.log
(time ./glue_branch 1 0 20000) 2>&1 | tee glue-branch-full.log
# Use the independent alternative-cover proof first: the original rule can
# also be replayed on the entire same branch unknown list.
(time ./glue_third_cover 1 0 1000000 branch-unknown.txt) 2>&1 | tee third-cover-full.log
if test -s third-cover-pilot-unknown.txt; then
  (time ./glue_third_hybrid 1 0 5000000 third-cover-pilot-unknown.txt) 2>&1 | tee third-hybrid-full.log
fi
python3 -S - <<'PY'
import pathlib,re
P=pathlib.Path('.')
def rows(f):return [tuple(map(int,s.split())) for s in P.joinpath(f).read_text().splitlines() if s.strip()]
def total(f):
 m=re.search(r'TOTAL (\d+) refuted (\d+) alive (\d+) nodes (\d+) timeouts (\d+)',P.joinpath(f).read_text())
 assert m,f
 n,r,a,*_=map(int,m.groups());assert n==r+a;return n,r,a
a,b,c,d=map(rows,['glue-representatives.txt','glue-survivors.txt','point-bound-survivors.txt','branch-unknown.txt'])
def keyed(L):
 k={r[:3]:r for r in L};assert len(k)==len(L);return k
for child,parent,prefix in [(b,a,4),(c,b,5),(d,c,5)]:
 X,Y=keyed(child),keyed(parent);assert X.keys()<=Y.keys() and all(r[:prefix]==Y[k][:prefix] for k,r in X.items())
assert len(a)==185619 and sum(r[3] for r in a)==646556
assert total('glue-point-full.log')==(len(b),len(b)-len(c),len(c))
assert total('glue-branch-full.log')==(len(c),len(c)-len(d),len(d))
n,r,u=total('third-cover-full.log');assert n==len(d) and u==len(rows('third-cover-pilot-unknown.txt'))
if u:
 h,j,k=total('third-hybrid-full.log');assert h==u and k==len(rows('third-hybrid-unknown.txt'))
 X,Y=keyed(rows('third-hybrid-unknown.txt')),keyed(rows('third-cover-pilot-unknown.txt'))
 assert X.keys()<=Y.keys()
 u=k
print('All stages accounted for; residual unknown:',u)
if u:raise SystemExit('Not a complete refutation. Deep recheck required.')
assert not any(P.glob('glue-*-candidate.txt'))
print('Complete exact search, conditional only on the cited point-degree bound and mathematical reduction.')
PY
