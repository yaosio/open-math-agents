# K=6 canonical binary chart and direct free-contact coverage

Ordinary regular-language argument, no enumeration in N. This covers star color consistency for direct free neighbors of the ordinary binary-marker families, leaving a small explicit list of source exceptions and the subsequent global connection of these free star orbits. It is not a complete K6 discrepancy proof.

## 1. Canonical binary x/y/w chart

For N≥3 consider representatives (s,T), s∈{1,2,3}, with T binary and containing at least one zero. The tags s=1,3,2 respectively are the isolated binary source x, its usual paired marker y, and its uniform forced marker w.

All such distinct representatives have full periods 6N and mutually disjoint F-orbits. To see this, a hypothetical alternative orientation to head t∈{1,2,3} cuts at some position j and translates by q=t−h mod6, where h is the old cut head. If j=0, h=s. The tail zero forces q∈{0,1}; q=1 would require all of T to be zero and would make the new tail all1, violating the required zero. Thus q=0 and the representative is unchanged.

For j>0, the cut head h is binary and q=t−h belongs to {0,1,2,3}. The original head s is now in the incremented prefix, so its transformed value s+q+1 must be binary. The only possibilities are (s,q)=(2,3),(3,2),(3,3). If (s,q)=(2,3) or (3,3), the new head must come from h=0, and every other binary tail letter in either the translated suffix or incremented prefix maps outside B. That is impossible because the tail has at least two positions. For (s,q)=(3,2), if h=1 then any original zero outside the cut is forbidden on either side; if h=0 then every other binary tail letter is forbidden. Both impossible. Thus no nonzero cut gives another chart representative. Since F^N translates by1, uniqueness proves full periods as well as disjointness. Small exhaustive sanity checks through N=8 found precisely 3(2^(N−1)−1) distinct chart keys, as expected; the proof does not depend on them.

## 2. A precise regular-language policy for direct free contacts

Let N≥5, w=(2,T) with T binary containing at least one zero and at least one 1. Inserting 4 at an ordinary tail position, retaining at least one 0 and 1 with a 0 after the inserted4, gives a free word v=(2,T') missing exactly3 and5. Its witnesses are 2 before4 and 4 before0. At a rotated same-tail contact with the uniform w, replacing donor 0 gives the constant star (anchor1,depth5), gap4; donor1 gives star (anchor2,depth5), gap3. No common translation is needed if the edited position is rotated to the head. Uniform-to-star transfer is exact.

Here is a deterministic choice policy, expressed solely by zero/one counts and order of first/last positions:

* If T has at least two zeros, there is a 1 before its first zero, and there are at least two 1s total, edit the earliest such 1 to4 (gap3).
* For all other T with at least two zeros, edit the penultimate zero to4 (gap4).
* If T has exactly one zero and at least two preceding 1s, edit the last preceding 1 to4 (gap3).

This covers every T with both symbols except the following explicit regular forms:

    E0 = 0·1^(N−2)          (sole zero adjacent to head),
    E1 = 1·0·1^(N−3)        (sole zero with one preceding 1).

It also omits the all-zero T (unique-one x). We will additionally exclude E2=0·0·1^(N−3) to avoid its direct-neighbor conflict with E1. E0 and all-zero T have no free one-edit neighbor; the previous sparse-square notes provide separate local gadgets for those. E1 and E2 each have exactly one possible free neighbor (2,4,0,1^(N−3)), with incompatible intended constant gaps 3 and4, so at least one of these direct routes must instead be modified.

## 3. Exact color consistency of all nonexceptional chosen free v

First check coincidences of identical raw v words. The marker4 occurs exactly once. For a zero-edit route, the marker is at the original penultimate zero and there is exactly one zero after it. For the donor1 route when there are ≥2 zeros, the marker precedes the original first zero and there are at least two zeros after it. Thus those cannot give the same raw v with different gaps. For the donor1 route when there is a sole zero, the marker is the last preceding1 and there are at least two preceding1s originally. Undoing the marker as a zero instead gives a source with two zeros, with a 1 before its first zero and at least N−3≥2 ones. That source is assigned the donor1 policy, not the zero-edit policy. So it cannot create the same v via gap4. If it had just one preceding 1, this argument would fail, precisely the excluded E1/E2 conflict.

Next consider different raw v representatives on the same F-orbit. Every v in scope is (2,tail over {0,1} plus exactly one4), with both0 and1 present, and at least one 0 after the4. It has missing3,5. If a nonzero cut at head h is translated to target head2, then q=2−h, forbidden suffix symbols are h+1,h+3 and forbidden prefix symbols h,h+2 (preimages of missing3,5). Target head2 must be unique, target marker4 must be unique.

* h=0: original head2 in prefix shifts by q+1=3 into missing5, impossible.
* h=1: original head2 in prefix maps to4; old marker4 must be in prefix (otherwise it maps to missing5). Original prefix0 maps to duplicate head2, forbidden. Any original1 in prefix maps to missing3, and any other1 in suffix maps to duplicate head2. Therefore the only possible raw form is (2,4,1,0^r). The alternative orientation is (2,1^r,4,0).
* h=4: q=−2. Original prefix0 maps to missing5 so none precedes4. Original suffix1 maps to missing5 so none follows4. The suffix must be exactly one0 (maps into unique marker4), so the only possible raw form is (2,1^r,4,0), with alternative (2,4,1,0^r).
* h=2: the marker head is unique so this is only the original zero cut and translation zero.

As N≥5, r=N−3≥2. The only two-orientation ambiguity is exactly the displayed pair. The policy assigns (2,4,1,0^r) via donor1 from source (2,1,1,0^r): the alternative zero-edit source (2,0,1,0^r) has at least three zeros and edits its penultimate zero elsewhere. The policy assigns (2,1^r,4,0) via donor1 from sole-zero source (2,1^(r+1),0): the alternative zero-edit source (2,1^r,0,0) has prior ones and chooses donor1 before the first0 elsewhere. Thus both orientations carry identical absolute star color (anchor2,depth5). There can be no conflicting gap assignment on their common orbit.

This proves that the entire nonexceptional regular-language union has a well-defined compatible free-star color map, despite an exponential number of possible binary tails. It includes all canonical nonconstant binary x except (i) all-zero tail, (ii) sole0 first, (iii) E1/E2 (only their conflicting direct route needs special handling). Attaching these free star orbits to each other or to a common connected safe subsystem remains a separate problem, particularly when v has few zeros/ones. The exceptional sparse gadgets themselves also need checking against this larger free-star chart when integrated globally.
