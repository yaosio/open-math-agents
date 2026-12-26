# Widened K6 exits with a large initial zero-run

Ordinary exact symbolic connection for every
H=(2,0^n,5,T1,0,2^m), T1 in 0*4 0*1[01]*,
n>=120, 0<=m<120. Together with agent_k6_trailing_routes.md,
this covers either of the two variable exterior runs if large.

Write r=sum(H) mod6 and j=3r+2. Use constant star anchor1 and
gap=sum(current word)−r, starting uniform.

1. Change the first zero of the initial n-run to5, giving a
   temporary front marker5 immediately after head2. The sole
   missing3 still has witness head2 before old4. Change the first
   j remaining zeros of that initial run to3, in order. At h such
   edits the gap is5+3h. Every h>=1 word is surjective.
2. Change the final remaining zero of the initial run (just
   before old5) to4. Checksum class r is now encoded by 3 count j.
3. Convert remaining initial zeros to an alternating 0,1,...
   segment by replacing every second position with1, left to
   right. This uses n−j−2>=101 positions, giving >=50 each
   binary letter, all before the newly inserted4 and old5/4.
4. Convert the trailing2 run left to right to alternating 0,1.
   Head2 is now unique. Restore the temporary front5 to0.

The completed word has exactly one head2, marker counts
(3,4,5)=(3r+2,2,1), rich ordinary counts, and all actual
4/5 markers preceded by >=4 zeros. It is in the existing broad
checksum-r active chart with the correct gap.

All edits preserve freeness, and after the first3 has been
inserted all stages remain surjective. The generic star-contact
lemma realizes each edit as a compatible orbit join.

## Exact collisions

agent_k6_prefix_routes.py checks six regular stage languages
(tag, added4, conversion, trailing conversion odd/even, done)
against all widened local-stage languages, direct-one-/two-4
supersets, P-chart/backbone, all seven previously proved trailing
route languages, and each other. It uses the exact NFA twisted-cut
algorithm of agent_k6_trailing_routes.py. No word-length cap.

The only hits are two opposite-direction **literal** equalities
between prefix-convert and prefix-tail-odd. The latter's inserted
terminal zero can be parsed as part of T1's unrestricted binary
suffix. Both classes are active, with checksum r fixed by count3
j and gap=sum−r, so these literal overlaps prescribe exactly
the same color. There are no nontrivial twisted collisions, so
full orbit periods and all other compatibility follow.

The tag stage count3 h uniquely determines gap5+3h; after tagging
the fixed count3 j determines r. Thus literal same-stage
duplicates cannot create color conflicts.

## Broad-chart exclusion during the route

Before removing the temporary front5, the raw orientation
violates the broad guard (>=4 prior zeros before every 4/5).
Even during the earliest tag edits the initial zero region
has >=101 remaining positions, and throughout conversion it
retains >=50 zeros. The only possible alternate cut translated
to broad head2 would start at some h:
- h=0 maps every other original0 to head2 or marker3, with
  combined capacity19, impossible.
- h=1 has a prior zero, because the converted prefix starts
  with0 and T1's retained1 comes after a large initial region.
  That prior zero shifts to duplicate target2.
- h=2 away from the original head is a trailing2; a retained
  T1-one precedes it and shifts to duplicate target2.
- h=3 maps original head2 in the prefix to duplicate2.
- h=4 or h=5 at one of the old or newly inserted late markers
  has >=50 prior zeros. These map to marker5 or4 respectively,
  exceeding their capacities.
- h=5 at the temporary front5 has >=50 original zeros in the
  suffix, mapping to marker3 beyond capacity18.

Hence no alternate broad orientation exists; the raw front5
stage is outside all broad charts. At the final edit the raw
word satisfies all guards, lies in its intended active
checksum class, and has the correct gap. The same cut exclusions
still apply (the front5 case disappears). All overlaps are
therefore coherent. Direct marker movement families and
P/backbone have already been excluded exactly.

This establishes the n>=120,m<120 branch independently of
the contents of T1. Residual cases have both exterior runs
bounded (<120), but may have arbitrarily long binary T1.
