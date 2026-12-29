# Order ten: complete perfect partition (ordinary exact certificate)

**Theorem (finite order 10).** The 1,334,961 derangements of a ten-point set admit a perfect partition into 148,329 sets of size nine. In fact the partition can be invariant under conjugation by PGL(2,9). This settles the next finite order of the Brualdi–Chiang–Li question, not the full all-order conjecture.

The complete compact witness is [pgl-order10-complete.txt](../certificates/pgl-order10-complete.txt): 276 rows of nine derangements each, identifying the nine finite field elements by digits 0–8 and infinity by 9. Expand the PGL(2,9) conjugacy orbit of each block. Field representation: F₃[i]/(i²+1), a+bi encoded as a+3b. The exact independent verifier constructs the group from elementary translations, inversion and nonsquare scaling, validates every base perfect set, deduplicates conjugate blocks, and rejects any repeated derangement across distinct blocks. Every resulting set is perfect since conjugation preserves the defining property. The resulting count equals the explicit inclusion–exclusion value !10.

The successful independent replay (Python standard library) was 4.580 seconds:
- 148,329 disjoint perfect sets
- 1,334,961 distinct derangements, all covered
- Number of representative blocks by conjugacy orbit size: 36:1, 45:1, 72:2, 90:6, 144:1, 180:11, 360:104, 720:150.
- SHA256 of the compact certificate: 52fbcf5c58dd10a76979ccc8fe791544001154b9732e82ee98d274b88273b59f.
- Verification is ordinary exact code, not a claim of Lean verification of the all-order theorem.

## What made order ten tractable

Hongmin Li's [Perfect Partitions of Derangements and Even Derangements for n≤9](https://rstation.ai/problems/math/papers/23) uses conjugation-invariant block orbits, so we extend and credit its method. To the best of the literature/registry checks performed on December 29, 2026, we found no earlier complete order-ten construction; Li's manuscript explicitly leaves n≥10 open, and Ferreri–Parameswaran–Yu, arXiv:2611.07118, treated n=10 only partially. No novelty claim beyond this search.

1. The full PΓL(2,9) group fails: a specific derangement has an order-32 centralizer that cannot preserve any perfect set containing it. The 14-subgroup certificate and independent literal row check are documented in ORDER-TEN.md. Switch to PGL.
2. PGL reduces the 1,334,961 derangements to exactly 2,000 conjugacy orbit IDs; the enumerator took 0.457s in the earlier run. Of these, 270 had nontrivial centralizer.
3. High-stabilizer blocks and a special-orbit cover handled all but two exceptional types. A fixed-free involution parity invariant explained why an even singleton could never be completed alone (INVOLUTION-PARITY.md). Two block replacements repaired the parity and finished the 270 exceptional types plus 380 generic types, leaving 1350 generic orbit IDs.
4. The residual-cover searches failed for a deeper reason: the determinant-product character χ modulo8 (DETERMINANT-PRODUCT.md), valid generally over every finite field. All generic perfect blocks have total χ equal to zero. The previously prepared PSL and PGL residuals had nonzero χ budgets, 3 and 2 respectively, so no generic search could possibly complete them. A targeted exact K8 block exchange adjusted the PGL residual sum to 0 in 0.33s.
5. With the repaired residue budget, greedy exact row completion reduced the 1350 generic orbit IDs to 108 and then the pool-based solver to 27. The small final 27-ID pool generated 2,876 candidate perfect blocks and solved its exact cover in 17 cover nodes, 32.8212s total. The repeated earlier failures were not evidence of impossibility of order ten; they were evidence of hidden bookkeeping obstructions.

This is a complete finite certificate plus a general invariant, not a proof that every order has a perfect partition. The successful search used a single purposeful independent helper for the special-orbit repairs and cross-checks; no external math model or prior certificate for order ten was used.

## Replay

From this directory's parent (the research task directory):
- `python source/verify.py certificates/pgl-order10-complete.txt pgl` verifies the entire certificate independently.
- `bash notes/REPRODUCE-PGL.sh` regenerates PGL, orbit ranks and reruns the successful generic search from its verified balanced special-block seed. It also checks the determinant budget and complete certificate. A compiler's iteration-order choices can alter the search path; the standalone certificate remains definitive.

On a fresh reconstructed workspace, the complete reproduction shell script exited zero, independently generated exactly the same certificate SHA256, and verified both copies. Final reduced exact search 34.9091s, two verifications 5.100s and 5.020s. See certificates/pgl-independent-replay.log.
