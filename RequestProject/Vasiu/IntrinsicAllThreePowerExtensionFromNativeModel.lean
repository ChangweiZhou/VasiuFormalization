import RequestProject.Vasiu.IntrinsicOriginalAllThreePowerAbelianExtension
import RequestProject.Vasiu.OriginalPointedDrinfeldBasisTransport

/-! Transport of the ACTUAL full graph-ideal bases through a pointed native
model, followed by the constructed DVR extension. This bounded receiver
retains its model input explicitly; field globalization discharges it. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K))) [SmoothOfRelativeDimension 1 A.hom]

theorem intrinsicAllThreePower_exists_abelianExtension_of_pointedNativeModel
    (W : WeierstrassCurve K) [W.IsElliptic]
    (e : A.carrier ≅ projectiveScheme W)
    (he : e.hom ≫ structureMorphism W = A.hom)
    (hp : A.one ≫ e.hom = yOriginSection W)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) A.hom,
      A.toCommGroupSchemeOver.IsDrinfeldBasisOver (3^n) (𝟙 _) P Q) :
    ∃ M : AbelianSchemeCore (Spec (CommRingCat.of R)),
      SmoothOfRelativeDimension 1 M.hom ∧
      Nonempty (Grp.mk ((M.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toCommGroupSchemeOver.overObj) ≅
          Grp.mk A.toCommGroupSchemeOver.overObj) := by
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
      e he hp (3^n) (𝟙 _) P Q).mpr hPQ
  obtain ⟨M,hM,⟨E⟩⟩ := intrinsicOriginalAllThreePower_exists_abelianExtension R W h2 h3 hn
  exact ⟨M,hM,⟨E ≪≫ (A.pointedGroupObjectIso (projectiveCommGroupScheme W) e he hp).symm⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.intrinsicAllThreePower_exists_abelianExtension_of_pointedNativeModel
