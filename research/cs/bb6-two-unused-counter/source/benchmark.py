"""Benchmark identical overflow sequences, exact final tape and step count."""
from counted_overflow import *
for cycles in [25,100,200]:
 n,k,seedsteps,_=seed()
 c=enc(n,0,(1<<k)-1);steps=seedsteps;start=time.monotonic();calls=0
 for _ in range(cycles):
  while True:
   c,t,g=macro_step(c);assert c is not None;steps+=t;calls+=1
   d=dec(*c)
   if d and d[2]&(d[2]+1)==0:break
 raw=time.monotonic()-start
 n2,k2,steps2,_=seed();start=time.monotonic()
 for _ in range(cycles):
  z=counted_map(n2,k2);assert z[0]=='a0';n2,k2,t=z[1:4];steps2+=t
 fast=time.monotonic()-start
 assert d==(n2,0,(1<<k2)-1) and steps==steps2
 print(cycles,'cycles',calls,'raw',raw,'map',fast,'speedup',raw/fast,'same config and step count',flush=True)
