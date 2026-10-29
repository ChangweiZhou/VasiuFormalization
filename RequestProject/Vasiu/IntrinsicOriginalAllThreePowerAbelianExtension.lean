import RequestProject.Vasiu.IntrinsicOriginalAllThreePowerGoodReduction
import RequestProject.Vasiu.NativeGoodReductionOriginalGroupModel

/-! An original native elliptic curve with full intrinsic bases at every
finite 3-power level extends to an actual relative-one abelian scheme over
the DVR. Its generic fibre is compared to the original independent native
group by a genuine group-object isomorphism. No good-reduction/model premise
is supplied, and no codimension-two healthy extension theorem is asserted. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

 theorem intrinsicOriginalAllThreePower_exists_abelianExtension
    (W : WeierstrassCurve K) [W.IsElliptic]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme W).hom,
      (projectiveCommGroupScheme W).IsDrinfeldBasisOver (3^n) (𝟙 _) P Q) :
    ∃ M : AbelianSchemeCore (Spec (CommRingCat.of R)),
      SmoothOfRelativeDimension 1 M.hom ∧
      Nonempty (Grp.mk ((M.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toCommGroupSchemeOver.overObj) ≅
          Grp.mk (projectiveCommGroupScheme W).overObj) := by
  obtain ⟨C,hmin,hgood⟩ := intrinsicOriginalAllThreePower_exists_minimal_goodReduction R W h2 h3 hfull
  letI := hmin
  letI := hgood
  exact ⟨nativeGoodReductionAbelianModel R (C • W),
    nativeGoodReductionAbelianModel_relativeOne R W C,
    ⟨nativeGoodReductionOriginalGroupIso R W C⟩⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicOriginalAllThreePower_exists_abelianExtension
