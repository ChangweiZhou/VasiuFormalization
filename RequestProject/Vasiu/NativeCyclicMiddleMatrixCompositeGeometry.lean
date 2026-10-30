import RequestProject.Vasiu.NativeCyclicMiddleMatrixCompositeDescent

/-! Literal composite readback and finite étale surjectivity of the actual
same-direction two-step quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "q₁" => cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C
local notation "q₂" => cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C

theorem cyclicMiddleMatrixCompositeHom_finiteEtale_surjective :
    IsFinite (q).left ∧ Etale (q).left ∧ Surjective (q).left := by
  have h₁ := cyclicMiddleMatrixFirstHom_finiteEtale_surjective R0 W e d N he hu A B hb C
  have h₂ := cyclicMiddleMatrixSecondHom_finiteEtale_surjective R0 W e d N he hd hu A B hb C
  letI : IsFinite (q₁).left := h₁.1
  letI : Etale (q₁).left := h₁.2.1
  letI : Surjective (q₁).left := h₁.2.2
  letI : IsFinite (q₂).left := h₂.1
  letI : Etale (q₂).left := h₂.2.1
  letI : Surjective (q₂).left := h₂.2.2
  rw [cyclicMiddleMatrixCompositeHom_left]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCompositeHom_finiteEtale_surjective
