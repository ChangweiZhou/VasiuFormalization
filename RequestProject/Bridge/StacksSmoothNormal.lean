import StacksFrontier.RingTheory.Smooth.RegularRing
import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Bridge to the Stacks Project formalization: smooth over a DVR is normal

A second, light bridge file beside `RequestProject/Bridge/Stacks.lean`. It imports only the
commutative algebra of `Stacks` that it uses, so that the modular endpoint does not depend on the
descent and curve files imported there. No other file of `RequestProject` imports `Stacks`.

* `VasiuICM.StacksBridge.isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_dvr`: every local
  ring of a scheme smooth over a discrete valuation ring is an integrally closed domain
  (a smooth algebra over a regular ring is regular, Stacks 056S; a regular local ring is a domain
  and integrally closed, Stacks 0567).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace VasiuICM.StacksBridge

/-- Every local ring of a scheme smooth over the spectrum of a regular ring is an integrally closed
domain. -/
theorem isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_regularRing {R : Type u} [CommRing R]
    [IsRegularRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f] (x : X) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ U.val := by
    rw [← TopologicalSpace.Opens.mem_iSup, iSup_affineOpens_eq_top]
    trivial
  let : IsRegularRing Γ(Spec (.of R), ⊤) :=
    IsRegularRing.of_ringEquiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  let φ := (f.appLE ⊤ U.val (le_top : U.val ≤ f ⁻¹ᵁ ⊤)).hom
  let : Algebra Γ(Spec (.of R), ⊤) Γ(X, U.val) := φ.toAlgebra
  let : Algebra.Smooth Γ(Spec (.of R), ⊤) Γ(X, U.val) :=
    (f.smooth_appLE (isAffineOpen_top _) U.property le_top).toAlgebra
  have hreg : IsRegularRing Γ(X, U.val) :=
    Algebra.isRegularRing_of_smooth Γ(Spec (.of R), ⊤) Γ(X, U.val)
  let P := U.property.primeIdealOf ⟨x, hxU⟩
  let : Algebra Γ(X, U.val) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) P.asIdeal :=
    U.property.isLocalization_stalk ⟨x, hxU⟩
  let ε : Localization.AtPrime P.asIdeal ≃+* X.presheaf.stalk x :=
    (IsLocalization.algEquiv P.asIdeal.primeCompl (Localization.AtPrime P.asIdeal)
      (X.presheaf.stalk x)).toRingEquiv
  have : IsRegularLocalRing (Localization.AtPrime P.asIdeal) := inferInstance
  have h₁ : IsDomain (Localization.AtPrime P.asIdeal) := IsRegularLocalRing.isDomain _
  have h₂ : IsIntegrallyClosed (Localization.AtPrime P.asIdeal) :=
    isIntegrallyClosed_of_isRegularLocalRing _
  exact ⟨ε.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv ε⟩

/-- **Smooth over a discrete valuation ring ⇒ normal**, in the form used by the modular tower. -/
theorem isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_dvr (O : Type u) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of O))
    (hfY : Smooth fY) (y : Y) :
    IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y) :=
  isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_regularRing fY y

end VasiuICM.StacksBridge
#print axioms VasiuICM.StacksBridge.isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_dvr
