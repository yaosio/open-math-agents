from pathlib import Path
s=Path(__file__).with_name('t21_excess_degrees.py').read_text();exec(s[:s.index('for T in range(10,22):')])
out={}
for T in range(10,22):
 o=T if T%2==0 else 21-T
 for d in seq(21,2*T,min(20,T)):
  if sum(v%2 for v in d)!=o or sum(v*v for v in d)<T*(21-T) or not graphic(d):continue
  d=tuple(sorted(v for v in d if v));out.setdefault((T,len(d)),[]).append(d)
for (T,n),ds in out.items():
 Path(f'/tmp/a21-zprofile-{T}-{n}.txt').write_text('\n'.join(' '.join(map(str,d))for d in ds)+'\n')
