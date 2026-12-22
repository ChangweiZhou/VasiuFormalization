import RequestProject.Vasiu.OriginalMarkedFamilyBaseChange
import RequestProject.Vasiu.IntrinsicBaseChangeSectionCombinations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Native linear combinations commute with the literal marked-section lift.
No replacement scalar algebra or chosen model enters this statement. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.AbelianSchemeCore
variable {R T : Type} [CommRing R] [CommRing T]
  (A : AbelianSchemeCore (Spec (.of R))) (g : Spec (.of T) ⟶ Spec (.of R))
  (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom) (a b : ℕ)

theorem localMarkedLiftSection_linComb :
    A.localMarkedLiftSection g
      (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b) =
    (A.baseChange g).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
      (A.localMarkedLiftSection g P) (A.localMarkedLiftSection g Q) a b := by
  let G := A.toCommGroupSchemeOver
  have hp : G.baseChangeProjectSection g
      (A.localMarkedLiftSection g (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b)) =
      G.baseChangeProjectSection g
        ((G.baseChange g).toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
          (A.localMarkedLiftSection g P) (A.localMarkedLiftSection g Q) a b) := by
    change G.baseChangeProjectSection g (G.baseChangeLiftSection g
      (schemeHomOverComp g (Category.comp_id g) (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b))) =
      G.baseChangeProjectSection g ((G.baseChange g).toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
        (G.baseChangeLiftSection g (schemeHomOverComp g (Category.comp_id g) P))
        (G.baseChangeLiftSection g (schemeHomOverComp g (Category.comp_id g) Q)) a b)
    simp only [localMarkedLiftSection, RelativeGroupLaw.linCombOver,
      CommGroupSchemeOver.baseChangeProjectSection_mul,
      CommGroupSchemeOver.baseChangeProjectSection_nsmul,
      CommGroupSchemeOver.baseChangeProjectSection_lift,
      RelativeGroupLaw.mul_natural, RelativeGroupLaw.nsmul_natural]
  apply Subtype.ext
  apply pullback.hom_ext
  · exact congrArg Subtype.val hp
  · exact (A.localMarkedLiftSection g
      (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b)).property.trans
      (((G.baseChange g).toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
        (A.localMarkedLiftSection g P) (A.localMarkedLiftSection g Q) a b).property.symm)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.localMarkedLiftSection_linComb
