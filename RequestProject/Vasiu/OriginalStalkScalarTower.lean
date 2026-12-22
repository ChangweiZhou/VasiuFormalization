import RequestProject.Vasiu.OriginalAffineDifferentialEquiv
import Mathlib.AlgebraicGeometry.Stalk

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual structural K/affine-section/stalk scalar compatibility at ANY
original point. This is not a chosen replacement stalk action. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

theorem originalSection_stalk_tower
    {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (U : X.Opens) (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    letI := f.sectionsAlgebra U
    letI := X.presheaf.algebra_section_stalk ⟨x,hx⟩
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
    IsScalarTower K Γ(X,U) (X.presheaf.stalk x) := by
  letI := f.sectionsAlgebra U
  letI := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  symm
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_injective
  change Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ U (by simp) ≫
    X.presheaf.germ U x hx) = _
  rw [Spec.map_comp,Spec.map_comp,Category.assoc,Spec.map_preimage]
  have hs := IsAffineOpen.SpecMap_appLE_fromSpec f
    (isAffineOpen_top (Spec (.of K))) hU (show U ≤ f ⁻¹ᵁ ⊤ by simp)
  rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv] at hs
  rw [hs,← Category.assoc]
  change hU.fromSpecStalk hx ≫ f = _
  rw [hU.fromSpecStalk_eq_fromSpecStalk]

end VasiuICM
#print axioms VasiuICM.originalSection_stalk_tower
