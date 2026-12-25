"""Rigorous simple per-fixed-goal bound, using direct or 3/7-move repairs
of each edge of one canonical Hamming path. Counts labeled canonical guards.
All states are normalized by complementing signs, no probability change."""
from fractions import Fraction
F=730;p=Fraction(666,F)
# A given desired effect is not directly enabled iff its guard set is a
# subset of the 6 literals false in the source, exactly 64 possibilities.
# Conditional on nonempty such set, k potential detours use distinct other
# variables' two effect rows, and each fixed-row edge has probability p.
q3=Fraction((2-p*p)**6-1,F) # exclude empty target effect, goal unreachable
# Recursive 7-move repair: choose any selected false guard on j, realize
# j flip and restoration each by a direct/3-detour excluding helper i.
# Each such repair has 5 eligible helpers; the sixth (i) may be absent
# or in the false set; independence holds since row i is fixed but unused.
# A two-step repair fails with probability <=2*q(no restriction on empty j).
qhelper=2*(2-p*p)**5/F
q7=Fraction(63,F)*2*qhelper
for w in (1,3,5,7):
 print('goal weight',w,'direct/3 detour exclusion',float(1-w*q3), '7-detour exclusion',float(1-w*q7),'bounds',1-w*q3,1-w*q7)
print('3-repair failure nonempty',q3,'7 repair failure bound',q7)
