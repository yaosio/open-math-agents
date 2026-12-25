import sys
B,L,K=map(int,sys.argv[1:4]);N=B+2*L-1;P=4*(B+1)
W=[];counts=[0]*P
for g in range(B+1):
 for c in range(4):
  for l in range(1,L+1):
   for a in range(max(0,g-2*l+1),g+1):
    p=g*4+c;idx=counts[p];counts[p]+=1;eq=[];partner=None
    def old(x):return x if x<g else x-1 if x>g else -1
    for j in range(l):
     x,y=old(a+j),old(a+j+l)
     if x<0 or y<0:partner=max(x,y)
     else:eq.append((x,y))
    W.append((p,idx,c,partner,eq))
width=max(counts)+1;A=H=S=0;R=[0]*N;Eq=[[0]*N for _ in range(N)];Const=[[0]*4 for _ in range(N)]
for p,idx,c,partner,eq in W:
 b=1<<(p*width+idx);A|=b
 for j,i in eq:Eq[i][j]|=b;R[i]|=b
 Const[partner][c]|=b;R[partner]|=b
for p in range(P):S|=1<<(p*width);H|=1<<(p*width+width-1)
NoneMask=[A^r for r in R]
def hx(n):return hex(n)
def arr(a):return '#['+','.join(map(hx,a))+']'
def matrix(a):return '#['+','.join(map(arr,a))+']'
code='''import Lean
/- Experimental kernel timing harness. Boolean computation only, not yet correctness proof. -/
namespace PackedPrefix
structure Data where
  n : Nat
  init : Nat
  high : Nat
  low : Nat
  absent : Array Nat
  constant : Array (Array Nat)
  equal : Array (Array Nat)
def data : Data :=
  ⟨N,A,H,S,ABS,CONST,EQ⟩
def atLeast : Nat → Nat → Bool
  | 0, _ => true
  | k+1, z => if z == 0 then false else atLeast k (z &&& (z-1))
def enough (d : Data) (k a : Nat) : Bool :=
  atLeast k ((((a+d.high-d.low) &&& d.high) ^^^ d.high))
def sfAppend (x y n : Nat) : Bool :=
  (List.range (n/2)).all fun t =>
    let l := t+1
    let mask := ((1 <<< l)-1) <<< (n-2*l)
    (((x ^^^ (x >>> l)) ||| (y ^^^ (y >>> l))) &&& mask) != 0
def keep (d : Data) (n c x y : Nat) : Nat :=
  let mask := (1 <<< n)-1
  let same := ((if c%2 == 0 then x ^^^ mask else x) &&&
    (if c/2 == 0 then y ^^^ mask else y))
  (List.range n).foldl
    (fun acc j => if same.testBit j then acc ||| (d.equal[n]!.getD j 0) else acc)
    (d.absent[n]! ||| d.constant[n]!.getD c 0)
def check (d : Data) (K : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, n, x, y, used, alive =>
    if enough d K alive then true
    else if n == d.n then false
    else (List.range (min 4 (used+1))).all fun c =>
      let X := x ||| ((c%2) <<< n)
      let Y := y ||| ((c/2) <<< n)
      if sfAppend X Y (n+1) then
        check d K fuel (n+1) X Y (max used (c+1)) (alive &&& keep d n c x y)
      else true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem computational_result : check data K (data.n+1) 0 0 0 0 data.init = true := by
  decide +kernel
end PackedPrefix
'''
code=code.replace('⟨N,A,H,S,ABS,CONST,EQ⟩','⟨'+','.join([str(N),hx(A),hx(H),hx(S),arr(NoneMask),matrix(Const),matrix(Eq)])+'⟩').replace('check data K (data.n+1)','check data '+str(K)+' (data.n+1)')
open(f'PackedPrefix{B}.lean','w').write(code)
print('B',B,'bytes',len(code),'bits',P*width,'witnesses',len(W))
