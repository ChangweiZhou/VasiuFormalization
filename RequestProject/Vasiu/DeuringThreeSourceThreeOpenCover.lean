import RequestProject.Vasiu.DeuringThreeOriginNeighborhoodOpenRefinement
import RequestProject.Vasiu.DeuringThreeYNegationOpenCover
import RequestProject.Vasiu.NativeCubicPuncturedNegationInvariant

/-! Genuine coverage by the constructed x-open, H-open, and native inverse
of the H-open. This does not yet identify a kernel or its rank. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K)

local instance : IsIso (projectiveNegation (sourceCurve a b)) := by
  change IsIso (projectiveNegationIso (sourceCurve a b)).hom
  infer_instance

def inverseOriginNeighborhoodInclusion :
    originNeighborhood a b ⟶ projectiveScheme (sourceCurve a b) :=
  originNeighborhoodInclusion a b ≫ projectiveNegation (sourceCurve a b)

instance inverseOriginNeighborhoodInclusion_isOpenImmersion :
    IsOpenImmersion (inverseOriginNeighborhoodInclusion a b) := by
  unfold inverseOriginNeighborhoodInclusion
  infer_instance

theorem inverseOriginNeighborhoodInclusion_opensRange :
    (inverseOriginNeighborhoodInclusion a b).opensRange =
      projectiveNegation (sourceCurve a b) ⁻¹ᵁ (originNeighborhoodInclusion a b).opensRange := by
  have hinv (p : projectiveScheme (sourceCurve a b)) :
      projectiveNegation (sourceCurve a b) (projectiveNegation (sourceCurve a b) p) = p := by
    change (projectiveNegation (sourceCurve a b) ≫ projectiveNegation (sourceCurve a b)) p = p
    rw [projectiveNegation_involutive]
    rfl
  apply TopologicalSpace.Opens.ext
  ext p
  constructor
  · intro hp
    obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hp
    apply Scheme.Hom.mem_opensRange.mpr
    refine ⟨q, ?_⟩
    change originNeighborhoodInclusion a b q =
      projectiveNegation (sourceCurve a b)
        (projectiveNegation (sourceCurve a b) (originNeighborhoodInclusion a b q))
    exact (hinv _).symm
  · intro hp
    obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
    apply Scheme.Hom.mem_opensRange.mpr
    refine ⟨q, ?_⟩
    change projectiveNegation (sourceCurve a b) (originNeighborhoodInclusion a b q) = p
    rw [hq, hinv]

theorem sourceThreeOpenCover (hb : IsUnit b) :
    ((nativePuncturedAffineChart (sourceCurve a b)).opensRange ⊔
      (originNeighborhoodInclusion a b).opensRange) ⊔
      (inverseOriginNeighborhoodInclusion a b).opensRange = ⊤ := by
  have hY := inputYChart_le_punctured_sup_origin a b
  have hN := (projectiveNegation (sourceCurve a b)).preimage_mono hY
  rw [Scheme.Hom.preimage_sup, nativePuncturedAffineChart_negation_preimage,
    ← inverseOriginNeighborhoodInclusion_opensRange] at hN
  apply top_unique
  rw [← inputY_negatedY_sup_eq_top a b hb]
  apply sup_le
  · exact hY.trans le_sup_left
  · exact hN.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.inverseOriginNeighborhoodInclusion_opensRange
#print axioms VasiuICM.DeuringThreeCandidate.sourceThreeOpenCover
