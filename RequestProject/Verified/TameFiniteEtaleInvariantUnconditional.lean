import RequestProject.Conditional.TameFiniteEtaleInvariant
import RequestProject.Verified.TameInvariantEtale

/-!
# Tame finite étale invariants: the project's package, discharged

`RequestProject/Conditional/TameFiniteEtaleInvariant.lean` isolated, as the named
hypothesis `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`, the standard invariant
theory input of §7 of `Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`,
Proposition `prop:downward-descent`):

> for a module-finite étale algebra `B` over a commutative ring `A`, acted on by a finite
> group `G` by `A`-algebra automorphisms with `|G|` invertible in `A`, the fixed subalgebra
> `B^G` is étale over `A`.

`VasiuICM.Verified.etale_fixedPoints_of_tame` proves this statement, so the package is no
longer a hypothesis: it is discharged here as
`VasiuICM.Verified.tameFiniteEtaleInvariantPackage`.
-/

universe uA uB uG

namespace VasiuICM
namespace Verified

open VasiuICM.Conditional

/-- **The tame finite étale invariant package, discharged.**

`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage` — the "standard invariant theory"
external interface of §7 of `Vasiu_integral_models_streamlined.tex` — is a theorem, proved
by `VasiuICM.Verified.etale_fixedPoints_of_hom`. -/
theorem tameFiniteEtaleInvariantPackage :
    TameFiniteEtaleInvariantPackage.{uA, uB, uG} where
  fixed_etale := by
    intro A B G _ _ _ _ _ rho hfinite hetale hcard
    exact etale_fixedPoints_of_hom rho hfinite hetale hcard

end Verified
end VasiuICM
