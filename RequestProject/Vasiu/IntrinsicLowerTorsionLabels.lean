import RequestProject.Vasiu.IntrinsicLowerBasisIndexSections
import RequestProject.Vasiu.IntrinsicTorsionIdentityTestIso
import RequestProject.Vasiu.CyclicThreeTargetTorsionLabelOpen

/-! Actual lower torsion labels and their covering from the original upper
basis, through the already proved annihilated-index theorem. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)
variable {m n : ℕ} [NeZero m] [NeZero n]

def lowerTorsionLabel (hmn : m ∣ n) (P Q : SchemeHomOver (𝟙 S) G.hom)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1) (i : Fin (m*m)) :
    S ⟶ (G.torsion m).carrier :=
  G.torsionLabelLift m (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) (n/m) P)
    (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) (n/m) Q)
    (G.lowerGenerators_torsion (𝟙 S) hmn P hP)
    (G.lowerGenerators_torsion (𝟙 S) hmn Q hQ) i

 @[reassoc] theorem lowerTorsionLabel_incl (hmn : m ∣ n)
    (P Q : SchemeHomOver (𝟙 S) G.hom)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1) (i : Fin (m*m)) :
    G.lowerTorsionLabel hmn P Q hP hQ i ≫ G.torsionIncl m =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q
        (DrinfeldIndex.lowerPairIndex (n := n) i) := by
  rw [lowerTorsionLabel, torsionLabelLift_incl]
  exact G.lowerBasisTuple_eq_upper (𝟙 S) hmn P Q hP hQ i

 theorem lowerTorsionLabels_cover [IsSeparated G.hom]
    [SmoothOfRelativeDimension 1 G.hom] [Etale (G.torsion n).hom]
    (hn : 2 ≤ n) (hmn : m ∣ n)
    (P Q : SchemeHomOver (𝟙 S) G.hom)
    (h : G.IsDrinfeldBasisOver n (𝟙 S) P Q)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1)
    (z : (G.torsion m).carrier) :
    ∃ (i : Fin (m*m)) (y : S), G.lowerTorsionLabel hmn P Q hP hQ i y = z := by
  let E := G.torsionIdealIdentityIso m
  obtain ⟨v, y, hv, hg⟩ := h.exists_annihilated_index G (𝟙 S) hn hmn (E.inv z)
  obtain ⟨i, hi⟩ := DrinfeldIndex.exists_lowerPairIndex_of_annihilated hmn v hv
  have hround : E.hom (E.inv z) = z := by
    have hh := congrArg (fun f : (G.torsion m).carrier ⟶ (G.torsion m).carrier => f z)
      E.inv_hom_id
    simpa using! hh
  have hpoint :
      G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q
        (DrinfeldIndex.pairEquiv v) y = G.torsionIncl m z := by
    have hh := congrArg (fun q => pullback.fst G.hom (𝟙 S) q) hg
    have hfst := congrArg (fun f : S ⟶ G.carrier => f y)
      (graphOver_fst G.hom
        (G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q (DrinfeldIndex.pairEquiv v))
        (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n (𝟙 S) P Q (DrinfeldIndex.pairEquiv v)))
    have hinc := congrArg
      (fun f : (G.torsionIdealOver m (𝟙 S)).subscheme ⟶ G.carrier => f (E.inv z))
      (G.torsionIdealIdentityIso_incl m)
    have hcalc := hfst.symm.trans (hh.trans hinc.symm)
    change G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q
      (DrinfeldIndex.pairEquiv v) y = G.torsionIncl m (E.hom (E.inv z)) at hcalc
    rw [hround] at hcalc
    exact hcalc
  refine ⟨i, y, ?_⟩
  apply (G.torsionIncl m).injective
  have hl := congrArg (fun f : S ⟶ G.carrier => f y)
    (G.lowerTorsionLabel_incl hmn P Q hP hQ i)
  rw [hi] at hl
  simpa only [Scheme.Hom.comp_apply] using! hl.trans hpoint

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.lowerTorsionLabels_cover
