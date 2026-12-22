import RequestProject.Vasiu.OriginalFieldPointedNativeModel
import RequestProject.Vasiu.IntrinsicNativeAllThreePowerEtaleExtension
import RequestProject.Vasiu.OriginalPointedDrinfeldBasisTransport

/-! The ORIGINAL relative-one abelian scheme acquires a produced good DVR
model whose actual three-torsion is finite étale. Original all-level bases
are transported through the actual field model; no integral marking or
extra model/étaleness hypothesis is introduced. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K))) [SmoothOfRelativeDimension 1 A.hom]

theorem intrinsicAllThreePower_exists_etaleThreeExtension
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) A.hom,
      A.toCommGroupSchemeOver.IsDrinfeldBasisOver (3^n) (𝟙 _) P Q) :
    ∃ M : AbelianSchemeCore (Spec (CommRingCat.of R)),
      SmoothOfRelativeDimension 1 M.hom ∧
      IsFinite (M.toCommGroupSchemeOver.torsion 3).hom ∧
      Etale (M.toCommGroupSchemeOver.torsion 3).hom ∧
      Nonempty (Grp.mk ((M.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toCommGroupSchemeOver.overObj) ≅
          Grp.mk A.toCommGroupSchemeOver.overObj) := by
  obtain ⟨W,hW,e,he,hp⟩ := A.exists_field_pointed_native_weierstrass_model
  letI := hW
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    change IsSeparated (structureMorphism W)
    infer_instance
  have he' : e.hom ≫ (projectiveCommGroupScheme W).hom = A.hom := he
  have hn : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme W).hom,
      (projectiveCommGroupScheme W).IsDrinfeldBasisOver (3^n) (𝟙 _) P Q := by
    intro n
    obtain ⟨P,Q,hPQ⟩ := hfull n
    refine ⟨⟨P.val ≫ e.hom, by rw [Category.assoc,he',P.property]⟩,
      ⟨Q.val ≫ e.hom, by rw [Category.assoc,he',Q.property]⟩, ?_⟩
    exact (A.isDrinfeldBasisOver_pointedIso_iff (projectiveCommGroupScheme W)
      e he' hp (3^n) (𝟙 _) P Q).mpr hPQ
  obtain ⟨M,hM,hfin,het,⟨E⟩⟩ :=
    intrinsicNativeAllThreePower_exists_etaleThreeExtension R W h2 h3 hn
  exact ⟨M,hM,hfin,het,
    ⟨E ≪≫ (A.pointedGroupObjectIso (projectiveCommGroupScheme W) e he' hp).symm⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.intrinsicAllThreePower_exists_etaleThreeExtension
