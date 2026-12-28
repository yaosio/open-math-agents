"""Test packed digit comparisons on identical modular closure inequalities."""
import json,sys,time
from pathlib import Path
sys.set_int_max_str_digits(0)
p=Path('intcomplexity');m=int(sys.argv[1]);B=int(sys.argv[2]);a,b=map(int,sys.argv[3:5]);D=json.load(open(p/f'periodic-{m}-{B}.json'));S=D['small'];C=D['C'];w=64;stride=w+1;M=1<<stride

def U(k):
 if k<B:return S[k]
 q,j=divmod(k-B,3);return [x*3**q for x in C[j]]
def pack(A):
 z=0
 for x in A[::-1]:assert 0<=x<(1<<w);z=(z<<stride)+x
 return z
A,Z,T=U(a),U(b),U(a+b);assert max(A)+max(Z)<1<<w
scalar=all(not x or not y or x+y<=T[(r+s)%m] for r,x in enumerate(A) for s,y in enumerate(Z));G=pack([0]*m) # guard digits separately
G=sum(1<<(stride*i+w) for i in range(m));mask=pack([bool(x) for x in Z]);P=pack(Z);Y=pack(T)
def rot(y,r,n):
 q=1<<(stride*r);return y//q+(y%q)*(1<<(stride*(n-r)))
packed=all(not x or (((G+rot(Y,r,m)-P-x*mask)&G)==G) for r,x in enumerate(A));assert packed==scalar==True
print('same exact addition tests',m*m,'packed tests',m,'valid',packed)
head='import Mathlib.Tactic\nset_option maxRecDepth 100000\nset_option maxHeartbeats 100000000\n'
def arr(name,x):return f'def {name} : Array Nat := #['+', '.join(map(str,x))+']\n'
s=head+arr('A',A)+arr('B',Z)+arr('C',T)+f'''def check : Bool := (List.range {m}).all fun r => (List.range {m}).all fun s =>
  let x := A[r]?.getD 0
  let y := B[s]?.getD 0
  x==0 || y==0 || decide (x+y ≤ C[(r+s)%{m}]?.getD 0)
theorem verified : check = true := by decide +kernel
#print axioms verified
''';(p/'lean/PackedScalarTest.lean').write_text(s)
s=head+arr('A',A)+f'''def G : Nat := {G}
def P : Nat := {P}
def M : Nat := {mask}
def Y : Nat := {Y}
def rot (y r : Nat) : Nat :=
  let q := 2^({stride}*r)
  y/q+(y%q)*2^({stride}*({m}-r))
def check : Bool := (List.range {m}).all fun r =>
  let x := A[r]?.getD 0
  x==0 || (((G+rot Y r-P-x*M) &&& G) == G)
theorem verified : check = true := by decide +kernel
#print axioms verified
''';(p/'lean/PackedVectorTest.lean').write_text(s)
