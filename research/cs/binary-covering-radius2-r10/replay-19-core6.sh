#!/usr/bin/env bash
# Reproduce the final 19/30 obstruction, assuming cap11 and the small-side
# affine-four-flat<=6 theorem (proved in a49-19-four-flat6-conditional.md).
# Requires Python 3 + NumPy and g++17. The intermediate 4.87m normalized
# profiles stream into the exact GL classifier rather than using a large file.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
work="${1:-$(mktemp -d)}"
mkdir -p "$work"
cp "$src"/a49_19_root8_classify.py "$src"/a49_19_root8_spectrum.cpp "$src"/a49_19_root8_independent.cpp "$src"/a49_19_root7_k4_classify.py "$src"/a49_19_root7_k4_spectrum.cpp "$src"/a49_19_root7_k4_independent.cpp "$src"/a49_19_root6_filter.cpp "$src"/a49_19_root6_classify.cpp "$src"/a49_19_root6_repeated_filter.cpp "$src"/a49_19_root6_repeated_classify.cpp "$src"/a49_19_root6_join.py "$src"/a49_19_core6_linear_check.py "$src"/a49_19_root6_linear_join.py "$src"/a49_19_root6_repeated_join.py "$src"/a49_19_core6_signed_mod_prune.cpp "$src"/a49_19_root6_signed_join.py "$src"/a49_19_core6_full_lift.cpp "$src"/a49_19_root6_full_lift_join.py "$src"/a49_19_core6_maskcheck.cpp "$src"/a49_19_root6_mask_replay.py "$work/"
cd "$work"
START=$(date +%s)
stage(){ echo "[$(( $(date +%s)-START )) seconds] $*"; }
cc(){ g++ -O3 -std=c++17 "$1" -o "$2"; }
stage "Generate both complete marked q16 profile catalogues"
python a49_19_root8_classify.py >root8-classify.log
cc a49_19_root8_spectrum.cpp ./root8
./root8 <a49-19-root8.in >a49-19-root8-spectrum.log
python a49_19_root7_k4_classify.py >root7-classify.log
cc a49_19_root7_k4_spectrum.cpp ./root7
./root7 <a49-19-root7.in >a49-19-root7-k4-spectrum.log
python - <<'PY'
import json,re
for k,log in [(8,'a49-19-root8-spectrum.log'),(7,'a49-19-root7-k4-spectrum.log')]:
 R=json.load(open(f'a49-19-root{k}-orbits.json'));L=open(log).read()
 P={(int(i),int(c))for i,c in re.findall(r'PROFILE (\d+) cent (\d+).*?valid [1-9]\d*',L)}
 assert len(P)==(39 if k==8 else 455)
 with open(f'a49-19-root{k}-marked-profiles.in','w')as f:
  for i,c in sorted(P):print(c,*R[i],file=f)
 print('marked q16 survivors',k,len(P))
PY
stage "Exhaust distinct and repeated normalized root-six profiles"
cc a49_19_root6_filter.cpp ./filter
cc a49_19_root6_classify.cpp ./class
./filter 2>filter-summary.log | ./class >a49-19-root6-classify.log 2>class-summary.log
cc a49_19_root6_repeated_filter.cpp ./repfilter
cc a49_19_root6_repeated_classify.cpp ./repclass
./repfilter 2>repfilter-summary.log | ./repclass >a49-19-root6-repeated-classify.log 2>repclass-summary.log
cat filter-summary.log repfilter-summary.log |tail -8
stage "Exact full quotient spectrum joins and XOR necessary checks"
python a49_19_root6_join.py >a49-19-root6-join.log
python a49_19_root6_linear_join.py >a49-19-root6-linear-join.log
python a49_19_root6_repeated_join.py >a49-19-root6-repeated-join.log
stage "Exact one-bit and simultaneous four-bit lift"
# Worker paths in the join scripts are fixed. Use a private path for this replay.
mkdir -p "$work/workers"
cc a49_19_core6_signed_mod_prune.cpp "$work/workers/signed"
cc a49_19_core6_full_lift.cpp "$work/workers/full"
sed -i "s|/tmp/a4919signedprune|$work/workers/signed|" a49_19_root6_signed_join.py
sed -i "s|/tmp/a4919fulllift|$work/workers/full|" a49_19_root6_full_lift_join.py
python a49_19_root6_signed_join.py >a49-19-root6-signed-join.log
python a49_19_root6_full_lift_join.py >a49-19-root6-full-lift-join.log
python - <<'PY'
import json,re
assert json.load(open('a49-19-root6-full-lift-keep.json'))==[]
L=open('a49-19-root6-full-lift-join.log').read()
assert L.splitlines()[-1]=="Counter({'NO': 108}) unmarked 0"
# Different exact enumeration orders may choose different intermediate witnesses;
# final proof nevertheless requires every marked case to be rejected.
print('PASS full closure, final marked cases',len(re.findall(r'^MARK .* NO ',L,re.M)))
PY
stage "Independent q16 tables and weaker small-mask replay"
cc a49_19_root8_independent.cpp ./root8ind
./root8ind <a49-19-root8.in >a49-19-root8-independent.log
cc a49_19_root7_k4_independent.cpp ./root7ind
./root7ind <a49-19-root7.in >a49-19-root7-k4-independent.log
python - <<'PY'
def parse(f):
 D={};r=[]
 for l in open(f):
  if l.startswith('KEEP '):r.append(l.strip())
  if l.startswith('PROFILE '):
   s=l.split();assert len(r)==int(s[10]);D[int(s[1]),int(s[3])]=sorted(r);r=[]
 return D
assert parse('a49-19-root8-spectrum.log')==parse('a49-19-root8-independent.log')
assert parse('a49-19-root7-k4-spectrum.log')==parse('a49-19-root7-k4-independent.log')
print('PASS independent projected tables')
PY
cc a49_19_core6_maskcheck.cpp "$work/workers/mask"
sed -i "s|/tmp/a4919maskcheck|$work/workers/mask|" a49_19_root6_mask_replay.py
python a49_19_root6_mask_replay.py >a49-19-root6-mask-replay.log
python - <<'PY'
import json,re
assert json.load(open('a49-19-root6-mask-replay-keep.json'))==[]
for f in ['a49-19-root6-full-lift-join.log','a49-19-root6-mask-replay.log']:
 a=[tuple(map(int,x))for x in re.findall(r'tested (\d+) lin (\d+) signed reject (\d+) nodes (\d+)',open(f).read())]
 assert len(a)==108 and sum(x[0]for x in a)==1009 and sum(x[2]for x in a)==1009
 print('PASS',f, '108 cases,1009 canonical profiles')
PY
stage "All 19/30 conditional cases refuted. Logs: $work"
