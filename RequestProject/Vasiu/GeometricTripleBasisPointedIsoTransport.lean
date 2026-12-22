import RequestProject.Vasiu.NativeGeometricDrinfeldBasisLift
import RequestProject.Vasiu.OriginalPointedDrinfeldBasisTransport
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

/-! Actual pointed-native transport of a single triple lift of an existing
higher basis. It preserves the exact previous generators, not merely the
original level-three marking. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic
variable {K : Type u} [Field K] [IsAlgClosed K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K))) [SmoothOfRelativeDimension 1 A.hom]

theorem exists_geometric_tripleBasis_of_pointedNativeIso
    (W : WeierstrassCurve K) [W.IsElliptic]
    (e : A.carrier ≅ projectiveScheme W)
    (he : e.hom ≫ structureMorphism W = A.hom)
    (hp : A.one ≫ e.hom = yOriginSection W)
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (hdiv : 3 ∣ N)
    (h3 : IsUnit (3 : K)) (huN : IsUnit (N : K))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver N (𝟙 _) P Q) :
    ∃ U V : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) A.hom,
      A.toCommGroupSchemeOver.IsDrinfeldBasisOver (3*N) (𝟙 _) U V ∧
      A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 U = P ∧
      A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 V = Q := by
  let H := projectiveCommGroupScheme W
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated H.hom := by change IsSeparated (structureMorphism W); infer_instance
  have he' : e.hom ≫ H.hom = A.hom := he
  have hei : e.inv ≫ A.hom = H.hom := by
    rw [← he', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let P' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) H.hom :=
    ⟨P.val ≫ e.hom, by rw [Category.assoc,he',P.property]⟩
  let Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) H.hom :=
    ⟨Q.val ≫ e.hom, by rw [Category.assoc,he',Q.property]⟩
  have hb' : H.IsDrinfeldBasisOver N (𝟙 _) P' Q' :=
    (A.isDrinfeldBasisOver_pointedIso_iff H e he' hp N (𝟙 _) P Q).mpr hb
  obtain ⟨U',V',hUV,hU,hV⟩ :=
    nativeGeometric_exists_drinfeld_triple_lift W N hN hdiv h3 huN P' Q' hb'
  let U : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) A.hom :=
    ⟨U'.val ≫ e.inv, by rw [Category.assoc,hei,U'.property]⟩
  let V : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) A.hom :=
    ⟨V'.val ≫ e.inv, by rw [Category.assoc,hei,V'.property]⟩
  have hu : U.val ≫ e.hom = U'.val := by simp only [U,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hv : V.val ≫ e.hom = V'.val := by simp only [V,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  refine ⟨U,V,?_,?_,?_⟩
  · apply (A.isDrinfeldBasisOver_pointedIso_iff H e he' hp (3*N) (𝟙 _) U V).mp
    have hU' : (⟨U.val ≫ e.hom, by rw [Category.assoc,he',U.property]⟩ :
        SchemeHomOver (𝟙 _) H.hom) = U' := Subtype.ext hu
    have hV' : (⟨V.val ≫ e.hom, by rw [Category.assoc,he',V.property]⟩ :
        SchemeHomOver (𝟙 _) H.hom) = V' := Subtype.ext hv
    simpa only [hU',hV'] using! hUV
  · apply Subtype.ext
    apply (cancel_mono e.hom).mp
    rw [CommGroupSchemeOver.native_nsmul_val,Category.assoc,
      A.pointedMorphism_mulByN H e.hom he' hp,← Category.assoc,hu]
    exact hU
  · apply Subtype.ext
    apply (cancel_mono e.hom).mp
    rw [CommGroupSchemeOver.native_nsmul_val,Category.assoc,
      A.pointedMorphism_mulByN H e.hom he' hp,← Category.assoc,hv]
    exact hV

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_geometric_tripleBasis_of_pointedNativeIso
