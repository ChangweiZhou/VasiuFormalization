import RequestProject.Vasiu.SchemeIdempotentsClosedThickening
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! Unique lifting of actual global idempotents across the subscheme of a
nilpotent ideal sheaf. This does not assert lifting of arbitrary sections. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {X : Scheme.{u}} (I : X.IdealSheafData)

theorem nilpotentIdeal_subschemeι_surjective (n : ℕ) (hI : I ^ (n+1) = ⊥) :
    Surjective I.subschemeι := by
  have hs : I.support = ⊤ := by
    rw [← I.support_pow_succ n,hI,Scheme.IdealSheafData.support_bot]
  constructor
  intro x
  have hx : x ∈ I.support := by rw [hs]; trivial
  change x ∈ (I.support : Set X) at hx
  rwa [← I.range_subschemeι] at hx

theorem scheme_idempotent_unique_lift_nilpotent_ideal
    (n : ℕ) (hI : I ^ (n+1) = ⊥)
    (e : Γ(I.subscheme,⊤)) (he : IsIdempotentElem e) :
    ∃! g : Γ(X,⊤), IsIdempotentElem g ∧ I.subschemeι.appTop.hom g = e := by
  letI : Surjective I.subschemeι := nilpotentIdeal_subschemeι_surjective I n hI
  exact scheme_idempotent_unique_lift_closed_thickening I.subschemeι e he

end VasiuICM
#print axioms VasiuICM.scheme_idempotent_unique_lift_nilpotent_ideal
