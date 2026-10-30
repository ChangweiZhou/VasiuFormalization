import RequestProject.Vasiu.ModularMatrixSectionReduction
import RequestProject.Vasiu.DrinfeldMatrixSectionComposition

/-! A literal residual identity fixes the lowered original ordered labels.
This is applied to the actual full-three marking, not just geometric points. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n m : ℕ} [NeZero n] [NeZero m] (hnm : n ∣ m)
  (P Q : SchemeHomOver t G.hom) (k : ℕ)
  (hP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t k P))^n = 1)
  (hQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t k Q))^n = 1)
  (A : Matrix (Fin 2) (Fin 2) (ZMod m))
  (hn : 2 ≤ n) (hA : A.map (ZMod.castHom hnm (ZMod n)) = 1)
include hP hQ hn hA

theorem matrixFirstSection_lower_of_reduction_one :
    G.toAnthropicRelativeGroupLaw.nsmul t k (G.matrixFirstSection t P Q A) =
      G.toAnthropicRelativeGroupLaw.nsmul t k P := by
  have h := G.modularColumn_lower_readback t hnm P Q k hP hQ (A 0 0) (A 1 0)
  change G.toAnthropicRelativeGroupLaw.nsmul t k (G.matrixFirstSection t P Q A) =
    G.matrixFirstSection t (G.toAnthropicRelativeGroupLaw.nsmul t k P)
      (G.toAnthropicRelativeGroupLaw.nsmul t k Q) (A.map (ZMod.castHom hnm (ZMod n))) at h
  rw [hA, G.matrixFirstSection_one t _ _ hn] at h
  exact h

theorem matrixSecondSection_lower_of_reduction_one :
    G.toAnthropicRelativeGroupLaw.nsmul t k (G.matrixSecondSection t P Q A) =
      G.toAnthropicRelativeGroupLaw.nsmul t k Q := by
  have h := G.modularColumn_lower_readback t hnm P Q k hP hQ (A 0 1) (A 1 1)
  change G.toAnthropicRelativeGroupLaw.nsmul t k (G.matrixSecondSection t P Q A) =
    G.matrixSecondSection t (G.toAnthropicRelativeGroupLaw.nsmul t k P)
      (G.toAnthropicRelativeGroupLaw.nsmul t k Q) (A.map (ZMod.castHom hnm (ZMod n))) at h
  rw [hA, G.matrixSecondSection_one t _ _ hn] at h
  exact h

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirstSection_lower_of_reduction_one
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecondSection_lower_of_reduction_one
