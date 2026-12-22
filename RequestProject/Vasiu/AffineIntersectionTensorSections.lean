import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.TensorProduct.Basic

/-! Literal tensor presentation of affine intersections. Both tensor legs
are the original restriction maps, so the presentation can carry triple
restriction diagrams through finite coefficient descent. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

/-- Use the identity Cartesian square with different affine opens. This avoids
transports to sections on the top opens of restricted schemes. -/
theorem affineIntersection_restriction_isPushout {X : Scheme.{u}}
    (W U V : X.affineOpens) (hUW : U.1 ≤ W.1) (hVW : V.1 ≤ W.1) :
    IsPushout
      (X.presheaf.map (homOfLE hUW).op)
      (X.presheaf.map (homOfLE hVW).op)
      (X.presheaf.map (homOfLE (show U.1 ⊓ V.1 ≤ U.1 from inf_le_left)).op)
      (X.presheaf.map (homOfLE (show U.1 ⊓ V.1 ≤ V.1 from inf_le_right)).op) := by
  let H : IsPullback (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) := .of_id_fst
  have hU : U.1 ≤ (𝟙 X) ⁻¹ᵁ W.1 := by simpa using! hUW
  have hV : V.1 ≤ (𝟙 X) ⁻¹ᵁ W.1 := by simpa using! hVW
  have hUV : U.1 ⊓ V.1 = (𝟙 X) ⁻¹ᵁ U.1 ⊓ (𝟙 X) ⁻¹ᵁ V.1 := by simp
  have hi := isIso_pushoutSection_of_isAffineOpen H hV hU hUV W.2 V.2 U.2
  have hp := (isIso_pushoutSection_iff H hV hU hUV).mp hi
  simpa [Scheme.Hom.appLE] using! hp

/-- An actual intersection section ring, not a supplied tensor comparison.
The two readbacks make subsequent cyclic triple diagrams literal. -/
theorem exists_affineIntersection_tensorSections {X : Scheme.{u}}
    (W U V : X.affineOpens) (hUW : U.1 ≤ W.1) (hVW : V.1 ≤ W.1) :
    letI := (X.presheaf.map (homOfLE hUW).op).hom.toAlgebra
    letI := (X.presheaf.map (homOfLE hVW).op).hom.toAlgebra
    ∃ E : (Γ(X,U.1) ⊗[Γ(X,W.1)] Γ(X,V.1)) ≃+* Γ(X,U.1 ⊓ V.1),
      (∀ a : Γ(X,U.1), E (a ⊗ₜ (1 : Γ(X,V.1))) =
        X.presheaf.map (homOfLE inf_le_left).op a) ∧
      (∀ b : Γ(X,V.1), E ((1 : Γ(X,U.1)) ⊗ₜ b) =
        X.presheaf.map (homOfLE inf_le_right).op b) := by
  letI := (X.presheaf.map (homOfLE hUW).op).hom.toAlgebra
  letI := (X.presheaf.map (homOfLE hVW).op).hom.toAlgebra
  let hp := affineIntersection_restriction_isPushout W U V hUW hVW
  let ht := CommRingCat.isPushout_tensorProduct Γ(X,W.1) Γ(X,U.1) Γ(X,V.1)
  let e := ht.isoPushout ≪≫ hp.isoPushout.symm
  refine ⟨e.commRingCatIsoToRingEquiv,?_,?_⟩
  · intro a
    have he : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ e.hom =
        X.presheaf.map (homOfLE (show U.1 ⊓ V.1 ≤ U.1 from inf_le_left)).op := by
      simp [e]
    exact ConcreteCategory.congr_hom he a
  · intro b
    have he : CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ e.hom =
        X.presheaf.map (homOfLE (show U.1 ⊓ V.1 ≤ V.1 from inf_le_right)).op := by
      simp [e]
    exact ConcreteCategory.congr_hom he b

end VasiuICM
#print axioms VasiuICM.affineIntersection_restriction_isPushout
#print axioms VasiuICM.exists_affineIntersection_tensorSections
