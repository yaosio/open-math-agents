# Literal aligned walk recombination and new full-pool proof method

Twelve diverse references in the 100006-class corpus. Canonical code
labels are not necessarily aligned: only four close literal unions
found in the initial canonical-reference screen. Instead single-swap
walks in literal coordinates, guided toward lower overlap with the
initial code, explored 56,810 actual valid99 states and retained 6750
distinct-within-reference literal codes (not claimed distinct isometry
classes). No zero-blocker extension found. Every retained code checked.
All 6750 screened r<=2,3,4,5,6 by existing audited exact algorithms,
no positive. Thus every possible100 overlaps each literal code or
image by at most92. Full r6 42.47s, 29,993,507 nodes.

Deterministic diverse 3-5-parent unions from the aligned walks,
107..175 word pools, generated 42904 distinct candidate pools.
Exact MIS reduction solver exhausted all42904 in9.35s, no cap or
positive; this is a scoped computational search, not independent
proof trace for all42k. Larger cumulative unions: 84 pools,
57 solver exhaustions including two full forests, 27 time caps.
Independent literal graph proof traces (not trusting solver status)
for the entire forests of 510 and518 retained codes with union sizes
201 and208 respectively: 3698 and3687 proof nodes checked, zero
100-code possible inside either full pool. Decode trace b64 with
base64 -d and verify with verify_union_mis_trace.py words trace 100.
Ten larger full forests (312..338 vertices) remain unresolved.
Full clique plus odd-cycle rank LP on full pools remains above100;
add all verified parent overlap caps92, no useful overlap dual
weights in pilot. Do NOT infer exclusion from LP>100 or caps.

New direct exact outsider circuit SAT: select outsiders O relative
to an actual99 parent P, z iff any chosen outsider blocks an old word;
unblocked old are included. A minimal net+1 augmentation has surplus
one and every hit blocker degree>=2; enforce both, plus mutual
compatibility. Thus existence in a union pool is equivalent to a
satisfying model (selected100). Add exact known parent overlap cuts
when independently screened. Pilot full316 pool underway, not yet
a result. Helper suggested strongest alternative for future:
branch on a closest known parent (must cover all possible closest
parents), then compare overlaps with its known swap neighbors; a
selected unique-blocker replacement would improve closest overlap
and is impossible in that branch. Larger proved exchange closures
yield analogous strict expansion. This is a proposed exact technique,
not yet a complete search.

Reproduce literal walks from broad checkpoint and parent IDs input
(g++ -O3 -std=c++17), then generate unions with included Python
script, either file or stdout. Screen all generated pools:
python global_broad_literal_union_candidates.py walks.txt - - 50000
| ./global_broad_corpus_union_batch 1 180 50000
The 6750-parent binary checkpoint format matches previous corpus
checkpoint; build header n,n,n,0,0 and sorted 99 uint16 IDs per code.
Source inputs and hashes saved; no need store large transient union
files or code walks. All results concern the 100-word target, not
classification of every 99 code or new global numerical upper bound.
