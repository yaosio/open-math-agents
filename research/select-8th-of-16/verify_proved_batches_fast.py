"""Replay with the same independent arithmetic and table lookup, but
replace expensive Python graph isomorphism search by native candidate
embedding followed by explicit relation and cardinality validation."""
import sys
from functools import lru_cache
from chronological_dominance import inclusion
from projection_bound import bits,below
import disk_oracle,forward_lower,replay_verified_chain,verify_no,symmetric_openings
@lru_cache(maxsize=150000)
def iso(P,Q):
 if P==Q:return True
 if len(P)!=len(Q) or sum(x.bit_count()for x in P)!=sum(x.bit_count()for x in Q):return False
 f=inclusion(P,Q)
 if f is None:return False
 assert sorted(f)==list(range(len(P))) and all(Q[f[x]]>>f[y]&1 for x,row in enumerate(P)for y in bits(row))
 return True
def same(P,k,Q,j):
 return k==j and len(P)==len(Q) and (iso(P,Q) or (k==len(P)+1-k and iso(below(P),Q)))
disk_oracle.iso=iso
forward_lower.iso=iso
forward_lower.same=same
replay_verified_chain.same=same
verify_no.same=same
symmetric_openings.iso=iso
exec(open('verify_proved_batches.py').read())
