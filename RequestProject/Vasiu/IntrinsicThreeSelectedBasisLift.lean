import RequestProject.Vasiu.IntrinsicDrinfeldBasisShear
import RequestProject.Vasiu.IntrinsicThreeFourSectionLabels

/-! The four actual signed-pair representatives lift to first generators of
actual higher-level bases via identity, swap and elementary shears. No generic
GL2 action, quotient kernel, or target full-level structure is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {K : Type u} [Field K]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of K)))

 def selectedLiftPair
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom) :
    Fin 4 → (SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom ×
      SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
  | 0 => (P, Q)
  | 1 => (Q, P)
  | 2 => (G.shearFirstSection (𝟙 _) P Q 1, Q)
  | 3 => (G.shearFirstSection (𝟙 _) P Q 2, Q)

 theorem selectedLiftPair_isBasis [IsSeparated G.hom] {n : ℕ} [NeZero n]
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
    (h : G.IsDrinfeldBasisOver n (𝟙 _) P Q) (hn : 2 ≤ n) (i : Fin 4) :
    G.IsDrinfeldBasisOver n (𝟙 _) (G.selectedLiftPair P Q i).1
      (G.selectedLiftPair P Q i).2 := by
  fin_cases i
  · exact h
  · exact h.swap G
  · exact h.shear G hn 1
  · exact h.shear G hn 2

 theorem selectedLiftPair_scaled_first
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
    (d : ℕ) (i : Fin 4) :
    G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d (G.selectedLiftPair P Q i).1 =
      G.threeFourSection
        (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d P)
        (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d Q) i := by
  apply (schemeHomOverEquivOverHom (𝟙 _) G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  fin_cases i <;>
    simp [selectedLiftPair, threeFourSection, threeFourIndex, nineSectionIndexInv,
      shearFirstSection, G.toAnthropicRelativeGroupLaw_nsmul,
      G.toAnthropicRelativeGroupLaw_linComb, mul_pow]
  all_goals rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Apply with n=3N and d=N (or n=3^(m+1), d=3^m). The lower first generator
is the exact selected section, not merely another nonzero three-torsion point. -/
theorem exists_basis_with_selected_lower_first [IsSeparated G.hom]
    {n : ℕ} [NeZero n]
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
    (h : G.IsDrinfeldBasisOver n (𝟙 _) P Q) (hn : 2 ≤ n) (d : ℕ) (i : Fin 4) :
    ∃ A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom,
      G.IsDrinfeldBasisOver n (𝟙 _) A B ∧
      G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d A =
        G.threeFourSection
          (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d P)
          (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d Q) i :=
  ⟨(G.selectedLiftPair P Q i).1, (G.selectedLiftPair P Q i).2,
    G.selectedLiftPair_isBasis P Q h hn i, G.selectedLiftPair_scaled_first P Q d i⟩

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.selectedLiftPair_isBasis
#print axioms VasiuICM.CommGroupSchemeOver.selectedLiftPair_scaled_first
#print axioms VasiuICM.CommGroupSchemeOver.exists_basis_with_selected_lower_first
