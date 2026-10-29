import RequestProject.Vasiu.DeuringThreeTorsionPreimage

/-! Original-only production of the finite flat Deuring map together with
its actual torsion-preimage factorizations and surjective target projections. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : (targetCurve a b).IsElliptic := target_isElliptic a b

theorem exists_finiteFlatMap_with_torsionPreimages :
    ∃ g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b),
      g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b) ∧
      (projectiveScheme (sourceCurve a b)).fromSpecStalk
          (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
        nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
          (canonicalLocalizedAffineMap a b) ∧
      yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b) ∧
      IsFinite g ∧ Flat g ∧ Surjective g ∧
      ∀ N : ℕ, ∃ j :
        pullback g ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N) ⟶
          (projectiveCommGroupScheme (sourceCurve a b)).torsionCarrier (3 * N),
        j ≫ (projectiveCommGroupScheme (sourceCurve a b)).torsionIncl (3 * N) =
          pullback.fst g ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N) ∧
        j ≫ (projectiveCommGroupScheme (sourceCurve a b)).torsionStruct (3 * N) =
          pullback.snd g ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N) ≫
            (projectiveCommGroupScheme (targetCurve a b)).torsionStruct N ∧
        Surjective (pullback.snd g
          ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N)) := by
  obtain ⟨g, hover, hgeneric, hpoint, _, _, hfinite, hflat, hsurj⟩ :=
    exists_finiteFlatSurjectiveGlobalGroupHom a b
  refine ⟨g, hover, hgeneric, hpoint, hfinite, hflat, hsurj, ?_⟩
  intro N
  exact ⟨actualTorsionPreimageToUpper a b g hover hpoint hgeneric N,
    actualTorsionPreimageToUpper_incl a b g hover hpoint hgeneric N,
    actualTorsionPreimageToUpper_over a b g hover hpoint hgeneric N,
    actualTorsionPreimage_to_target_surjective a b g hover hgeneric N⟩

#print axioms exists_finiteFlatMap_with_torsionPreimages
end VasiuICM.DeuringThreeCandidate
