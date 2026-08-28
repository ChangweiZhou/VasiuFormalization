import RequestProject.Conditional.AE3EasyRangeTorusRecovery
import RequestProject.Conditional.MixedRangeSl2WeightRecovery
import RequestProject.Conditional.StandardSl2CorootWeights
import RequestProject.Conditional.StandardRootCorootWeightRecovery

/-!
# Public AE.3 numerical root-string cone

This entry point exports the finite definition of `s(H',M)`, the implication
from `p ≥ s` to root-coordinate degree `< p`, and the elementary easy-range
implication from `p > 2s` and the standard weight-difference bound to
nondivisibility modulo `p`.

For supplied actual standard-subtorus character and Lie-action data, it also
constructs `PLieRecoverableTorusData` and proves the easy-range faithful
torus-recovery theorem.

Status: the easy range is complete.  In the mixed range, aggregate integral
standard-coroot submodules and full-character candidates indexed by the vector
of simple-coroot pairings are verified; multiplicity labels are not exported
as character invariants.  Integral descent of the aggregate intersections,
instantiation by Vasiu's actual representations, and the assertion that the two
lifted tori extend the same actual generic action are exact source inputs.
Conditional on those inputs and faithfulness,
`ae3_torusRecovery_of_s_le_p_le_two_mul_s` derives represented maximal-torus
equality.
-/
