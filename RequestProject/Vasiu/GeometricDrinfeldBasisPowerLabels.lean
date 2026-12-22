import RequestProject.Vasiu.GeometricDrinfeldBasisSectionSpan
import RequestProject.Vasiu.GeometricDrinfeldBasisOfSectionBijection
import RequestProject.Vasiu.ThreePowerLiftGroupArithmetic

/-! Exact translation between finite exponent pairs in the represented section
group and the original intrinsic graph-basis labels. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {K : Type u} [Field K] [IsAlgClosed K]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of K)))
local notation "S" => Spec (CommRingCat.of K)

 theorem basisTuple_powerLabels (n : ℕ) (P Q : SchemeHomOver (𝟙 S) G.hom)
    (i : Fin (n*n)) :
    G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q i =
      (ThreePowerLiftGroupArithmetic.labels n (schemeHomOverToOverHom P)
        (schemeHomOverToOverHom Q) (finProdFinEquiv.symm i)).left := by
  change (schemeHomOverToOverHom
    (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) P Q (i.val/n) (i.val%n))).left = _
  rw [G.toAnthropicRelativeGroupLaw_linComb]
  rfl

 theorem geometricBasis_powerLabels_injective {n : ℕ} [NeZero n]
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom] [Etale (G.torsion n).hom]
    (P Q : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver n (𝟙 S) P Q) :
    Function.Injective (ThreePowerLiftGroupArithmetic.labels n
      (schemeHomOverToOverHom P) (schemeHomOverToOverHom Q)) := by
  intro z w he
  apply finProdFinEquiv.injective
  apply G.geometricBasis_tuple_injective P Q hb
  rw [G.basisTuple_powerLabels, G.basisTuple_powerLabels]
  simpa only [Equiv.symm_apply_apply] using! congrArg (fun f => f.left) he

 theorem geometricBasis_powerLabels_span {n : ℕ} [NeZero n]
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom] [Etale (G.torsion n).hom]
    (hn : 2 ≤ n) (P Q : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver n (𝟙 S) P Q)
    (T : Over.mk (𝟙 S) ⟶ G.overObj) (hT : T^n = 1) :
    ∃ z : Fin n × Fin n, ThreePowerLiftGroupArithmetic.labels n
      (schemeHomOverToOverHom P) (schemeHomOverToOverHom Q) z = T := by
  let U := overHomToSchemeHomOver T
  have hU : (schemeHomOverToOverHom U)^n = 1 := by
    simpa only [U, schemeHomOverToOverHom_overHomToSchemeHomOver] using! hT
  obtain ⟨i, hi⟩ := G.geometricBasis_section_span hn P Q hb U hU
  refine ⟨finProdFinEquiv.symm i, ?_⟩
  apply Over.OverMorphism.ext
  rw [G.basisTuple_powerLabels] at hi
  exact hi

 theorem geometricBasis_of_powerLabels (n : ℕ)
    [IsSeparated G.hom] [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]
    (P Q : SchemeHomOver (𝟙 S) G.hom)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1)
    (hi : Function.Injective (ThreePowerLiftGroupArithmetic.labels n
      (schemeHomOverToOverHom P) (schemeHomOverToOverHom Q)))
    (hs : ∀ T : Over.mk (𝟙 S) ⟶ G.overObj, T^n = 1 →
      ∃ z : Fin n × Fin n, ThreePowerLiftGroupArithmetic.labels n
        (schemeHomOverToOverHom P) (schemeHomOverToOverHom Q) z = T) :
    G.IsDrinfeldBasisOver n (𝟙 S) P Q := by
  apply G.geometric_isDrinfeldBasis_of_section_bijection n P Q hP hQ
  · intro i j hij
    apply finProdFinEquiv.symm.injective
    apply hi
    apply Over.OverMorphism.ext
    simpa only [G.basisTuple_powerLabels] using! hij
  · intro T hT
    obtain ⟨z,hz⟩ := hs (schemeHomOverToOverHom T) hT
    refine ⟨finProdFinEquiv z, ?_⟩
    rw [G.basisTuple_powerLabels, Equiv.symm_apply_apply]
    exact congrArg (fun f => f.left) hz

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_powerLabels_injective
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_powerLabels_span
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_of_powerLabels
