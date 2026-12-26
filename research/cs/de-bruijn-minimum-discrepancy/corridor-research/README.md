# A universal local voltage-correction corridor

**Fully Lean verified:** `FiveCorridorResult.corridor_exists` proves for
every integer r>=0 (word order N=3r+11) that there exist five distinct
free increment-register orbits linked in a four-edge corridor. With
any fixed common star anchor, any two prescribed endpoint star depths
are compatible with some choice of the three intermediate depths.
The proof uses only propext, Classical.choice, Quot.sound.

Mechanism: each adjacent pair has two separate legal head-edit
contacts, of relative voltage 2 or 3 modulo 5. Four choices permit
net voltages 8,9,10,11,12, i.e. all residues. The formal
`voltage_contact` theorem translates the words to align the source
head with the prescribed starting depth and certifies the exact
buffer transfer. The `corridor` theorem gives all four contacts
simultaneously, with one chosen depth per intermediate orbit.
The pairwise distinction of the orbits is proved by their unequal
numbers of nonzero twisted differences (3,5,7,9,11).

Explicit pattern: let Z=0^r, B=Z003, A=00B, D=Z323,
C=B23=00D, E=D23. Five twisted-difference necklaces:
ABB, CBB, CDB, CDD, EDD. All have length 3r+11 and sum -1
modulo 5. An edit of an appropriate zero pair into 32 produces
the next necklace verbatim; editing its initial zero pair into 23
produces the next necklace up to cyclic rotation. The state
representation is minus the running prefix sum. Each of the three
blocks has sum 3, so the block endpoints contain 2,4,1 in sequence.
A zero prefix of the first block gives a 0 somewhere as well.
Thus every missing letter (if any) is 3, witnessed by 2 before 4:
every orbit is free. This is a mathematical all-order argument,
not inferred from the finite tests.

This settles a **local** compatibility obstruction for an infinite
family of orders. It does NOT prove the existence of a connected
terminal subsystem, nor that arbitrary forced orbits can access both
ends by unused disjoint free paths. No full H4 theorem is claimed.
The exploratory census and scripts are included, including failed
restricted approaches. The local pair-sum rules leave many
components; a single fixed sum covers only about half of the forced
orbits. Padding an arbitrary short corridor failed, whereas the
explicit pattern works symbolically. Direct no-full-state tests for
r=0..97 passed, prior to the kernel proof.

Order-nine separate result: complete clean replay of all 97 source
modules took 767.920s wall (12m47.920s), 2 workers, and the root
reported standard axioms only. This is local modular verification,
not an official single-file LTS acceptance.
