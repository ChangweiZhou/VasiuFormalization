import RequestProject.Vasiu.NativeCubicCyclicQuotientCommGroup

/-! Explicitly typed native Over quotient map and its native IsMonHom witness.
This keeps group instances visible without unfolding a forgetful functor. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)


def nativeCyclicQuotientProjectionOverHom : (projectiveCommGroupScheme W).overObj ⟶
    (nativeCyclicQuotientCommGroup W n hu P Q hn hb).overObj :=
  (nativeCyclicQuotientGroupHom W n hu P Q hn hb).hom.hom

instance nativeCyclicQuotientProjectionOverHom_isMonHom :
    IsMonHom (nativeCyclicQuotientProjectionOverHom W n hu P Q hn hb) :=
  (nativeCyclicQuotientGroupHom W n hu P Q hn hb).hom.isMonHom_hom

@[simp] theorem nativeCyclicQuotientProjectionOverHom_left :
    (nativeCyclicQuotientProjectionOverHom W n hu P Q hn hb).left =
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb := rfl

#print axioms nativeCyclicQuotientProjectionOverHom_isMonHom
end VasiuICM.WeierstrassCubic
