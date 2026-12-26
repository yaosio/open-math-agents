# Independent falsification audit (passed)

Scope: order-three balanced, pure-zero-anchored difference-lift construction; not unrestricted de Bruijn existence.

## Algebraic checks

If d is feasible for every translated cycle, define shifted metric d^r_ab=d_(a+r,b+r). The inequalities for d^r at translate j are exactly those of d at translate j+r, with the base prefix indices a-j,b-j unchanged. Thus averaging preserves feasibility. Summing the k shifts yields integer v[r]=sum_a d_(a,a+r), which satisfies v[r]+v[-r]=nk and cyclic triangle inequalities. At anchor j=0, multiplying the common box by k gives the exact ceil/floor bounds implemented in presolve. No rounding in the wrong direction. A balanced W lies on a closed quotient-height walk through zero; hence every triple in it is present in the SCC of zero. Each difference pair occurs once and each letter occurs k times in each of the three cyclic triple coordinates. The three independent Hall tests are necessary.

Let a contact join cycles j,h at prefix positions t,s, with prefix count arrays P_t,P_s. Equality of G_j−G_h at coordinates j and h yields

    P_t[0]−P_t[h−j]−P_s[j−h]+P_s[0]=n.

For a distinct third label a, equality at coordinates a and j yields

    T=P_s[a−h]−P_s[j−h]−P_t[a−j]+P_t[0]
     =d_ja−d_ha+d_hj.

By complementarity this equals d_ah+d_ja−d_jh and d_hj+d_ah−d_aj. These are respectively instances (h,j,a),(j,a,h),(a,h,j) of the common-box left-hand side. Each must lie between minus the corresponding prefix minimum and n minus its maximum; the reverse has value n−T. This justifies all six bounds in the prefilter. The last coefficient interval uses independent 0≤d_ab≤n, so is a sound relaxation. The conditional inequalities enforce the required equality when a contact is selected, and become redundant bounds when deselected. Every nontrivial cut avoiding translate zero has at least a selected contact iff the undirected contact graph is connected.

## Positive controls

Run `python agent_special_filter_audit.py` from helper-network. It checks the known k=5,6,7 witness and every multiplicative alphabet automorphism modulo k (4+2+6=12 cases). It reconstructs true contacts using independent G equalities, checks every prefilter rejection against actual contacts, and runs the actual optimization solver on the original three witnesses. It also confirms the precise cycle arcs remain inside both anchored and unanchored circulation graphs, and that both k6 averaged rounded classes survive recorded exact LP exclusions.

| k | SCC | Cross-cycle context candidates | Exact contacts | Retained contact candidates | Actual solver verified success |
|---|---:|---:|---:|---:|---|
| 5 | 51 | 215 | 5 | 5 | yes |
| 6 | 160 | 462 | 6 | 24 | yes |
| 7 | 448 | 840 | 7 | 28 | yes |

No valid contact or candidate witness was excluded. Explicit precondition: W must already be rotated to its pure-0 n-run, and balanced. The actual verifier asserts this. Do not use the filters as general impossibility certificates for unconstrained words or interpret numerical MILP timeout/infeasibility as independently checked proof.
