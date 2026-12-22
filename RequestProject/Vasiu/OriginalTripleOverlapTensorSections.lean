import RequestProject.Vasiu.AffineIntersectionTensorSections
import RequestProject.Vasiu.OriginalFinitePresentationAffineAtlas

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original triple-overlap tensor presentations. The repeated Ui in
the target is intentional: it keeps both original restriction arrows literal.
Cyclic reassociation is a separate equality of opens, not an assumed cocycle. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem exists_affineAtlas_triple_tensorSections
    (U V W : A.carrier.affineOpens) :
    let UV := U.1 ⊓ V.1
    let UW := U.1 ⊓ W.1
    letI := (A.carrier.presheaf.map (homOfLE (show UV ≤ U.1 from inf_le_left)).op).hom.toAlgebra
    letI := (A.carrier.presheaf.map (homOfLE (show UW ≤ U.1 from inf_le_left)).op).hom.toAlgebra
    ∃ E : (Γ(A.carrier,UV) ⊗[Γ(A.carrier,U.1)] Γ(A.carrier,UW)) ≃+*
        Γ(A.carrier,UV ⊓ UW),
      (∀ a : Γ(A.carrier,UV), E (a ⊗ₜ (1 : Γ(A.carrier,UW))) =
        A.carrier.presheaf.map (homOfLE inf_le_left).op a) ∧
      (∀ b : Γ(A.carrier,UW), E ((1 : Γ(A.carrier,UV)) ⊗ₜ b) =
        A.carrier.presheaf.map (homOfLE inf_le_right).op b) := by
  exact exists_affineIntersection_tensorSections U
    ⟨U.1 ⊓ V.1,A.identityDivisor_affine_intersection U V⟩
    ⟨U.1 ⊓ W.1,A.identityDivisor_affine_intersection U W⟩ inf_le_left inf_le_left

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_affineAtlas_triple_tensorSections
