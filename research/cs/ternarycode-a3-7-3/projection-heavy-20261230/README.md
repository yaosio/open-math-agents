# Heavy triple-coordinate fibers: whole-projection theorem

Target: 100 ternary length-7 words at minimum distance 3. A prefix fiber is heavy if its four-coordinate tail code has at least seven words. The exact tail and parity-plane arguments in the preceding checkpoint are strengthened here. This is a necessary-condition theorem, not a solution or nonexistence proof.

The exact two-center cluster replay excludes five heavy fibers in any parity plane. Its surviving 24 normalized local candidates all force an identical pair of tails at prefixes of distance two, violating minimum distance three. The script checks the counts and distances.

Every heavy prefix has six covered neighbors, every covered neighbor has at most three heavy neighbors, and a covered nonheavy fiber adjacent to heavy occupancy 7+e_i has capacity at most 2-e_i. Write H for heavy count, U for uncovered nonheavy count, and e for total heavy excess above seven. Uncovered fibers have size at most six, and sum of neighbor maximum excesses is at least 2e. Total size is at most 54+5H+4U-e. The finite enumeration of distance-two-or-more heavy prefix sets in the 27-vertex ternary cube, with at most four in each parity plane, excludes H>=5 by this inequality. Thus each of 35 triple-coordinate projections has at most four heavy fibers. With H=4 only U=7 or 8 survive, in four isometry orbits (648,54,324,324). H=3 requires U>=8. The exact occupancy floor guards follow by comparing capacity slack against deficit of a single uncovered fiber.

The projection-heavy3 encoder includes the aggregate inequality, the occupancy floors and the independent F7 gap. Its source and construction logs are saved here; independent review confirmed all aggregate and guard formulas. No 100-word witness is claimed.
