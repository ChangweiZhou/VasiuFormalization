import RequestProject.Vasiu.FiniteGeometricFieldLabeledScheme
import RequestProject.Vasiu.CyclicThreeTargetTorsionLabelOpen
import RequestProject.Vasiu.IntrinsicDrinfeldBasisOfLabeledKernelIso

/-! For the actual finite étale torsion scheme, injectivity and spanning of
actual group sections produce the original graph-divisor basis. This receiver
is used with the explicit lifted-generator arithmetic, not a rank formula. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {K : Type u} [Field K] [IsAlgClosed K]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of K))) [IsSeparated G.hom]
local notation "S" => Spec (CommRingCat.of K)

 theorem geometric_isDrinfeldBasis_of_section_bijection
    (n : ℕ) [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hA : (schemeHomOverToOverHom A)^n = 1)
    (hB : (schemeHomOverToOverHom B)^n = 1)
    (hinj : Function.Injective (G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) A B))
    (hspan : ∀ T : SchemeHomOver (𝟙 S) G.hom,
      (schemeHomOverToOverHom T)^n = 1 →
      ∃ i : Fin (n*n), G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) A B i = T.val) :
    G.IsDrinfeldBasisOver n (𝟙 S) A B := by
  let l := G.torsionLabelLift n A B hA hB
  have hl : ∀ i, l i ≫ (G.torsion n).hom = 𝟙 S :=
    G.torsionLabelLift_over n A B hA hB
  have hi : Function.Injective l := by
    intro i j hij
    apply hinj
    have hh := congrArg (fun f => f ≫ G.torsionIncl n) hij
    simpa only [l, G.torsionLabelLift_incl] using! hh
  have hs : ∀ p : S ⟶ (G.torsion n).carrier,
      p ≫ (G.torsion n).hom = 𝟙 S → ∃ i, l i = p := by
    intro p hp
    let T : SchemeHomOver (𝟙 S) G.hom := ⟨p ≫ G.torsionIncl n, by
      rw [Category.assoc, G.torsionIncl_comp_hom]
      exact hp⟩
    have ht : (schemeHomOverToOverHom T)^n = 1 := by
      apply (G.section_pow_eq_one_iff (𝟙 S) T n).mpr
      change (p ≫ G.torsionIncl n) ≫ G.mulByN n = _
      rw [Category.assoc, G.torsionIncl_comp_mulByN, ← Category.assoc]
      change (p ≫ (G.torsion n).hom) ≫ G.one = _
      rw [hp]
    obtain ⟨i, hi⟩ := hspan T ht
    refine ⟨i, ?_⟩
    apply (cancel_mono (G.torsionIncl n)).mp
    rw [show l i ≫ G.torsionIncl n = _ from G.torsionLabelLift_incl n A B hA hB i]
    exact hi
  letI : IsIso (Sigma.desc l) :=
    finiteGeometricField_labels_isIso (G.torsion n).hom l hl hi hs
  apply G.isDrinfeldBasisOver_of_labeledKernelIso A B (asIso (Sigma.desc l))
  intro i
  simp only [asIso_hom, Sigma.ι_desc_assoc]
  exact G.torsionLabelLift_incl n A B hA hB i

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometric_isDrinfeldBasis_of_section_bijection
