import RequestProject.Vasiu.GeometricPrescribedBasisPointedIsoTransport
import RequestProject.Vasiu.NativeCubicBaseChangeOfCurveEq
import RequestProject.Vasiu.OriginalNativeCoefficientRestrictionSections
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift
import RequestProject.Vasiu.UniversalPrescribedThreePowerAlgebraChoice

/-! Actual geometric-field lifts on the SAME original universal family.
The coefficient base-change isomorphism identifies the native geometric
cubic; full basis ideals and lowered sections are transported back through
the actual Cartesian family, not replaced by an unrelated native model. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem universalGeometric_exists_prescribed_threePower_basis (r : ℕ) :
    ∃ P Q : SchemeHomOver
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
        (universalAbelianScheme R).hom,
      (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+1))
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) P Q ∧
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (3^r) P).val = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) ≫
          (universalIntrinsicFirst R).val ∧
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (3^r) Q).val = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) ≫
          (universalIntrinsicSecond R).val := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let A := (universalAbelianScheme R).baseChange g
  let W := (universalCurve R).map (algebraMap (CoordinateRing R) K)
  letI : (universalCurve R).IsElliptic := universalCurve_isElliptic R
  letI : W.IsElliptic := inferInstance
  letI : IsSeparated G.hom := inferInstance
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 A.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd (universalAbelianScheme R).hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _
      (projectiveCurveToBase_smoothOfRelativeDimension R)
  let e : A.carrier ≅ projectiveScheme W :=
    nativeCubicBaseChangeOfCurveEq (universalCurve R) (algebraMap (CoordinateRing R) K) W rfl
  have he : e.hom ≫ structureMorphism W = A.hom :=
    nativeCubicBaseChangeOfCurveEq_over (universalCurve R) (algebraMap (CoordinateRing R) K) W rfl
  have hp : A.one ≫ e.hom = yOriginSection W := by
    rw [← AbelianSchemeCore.sectionBaseChangeLift_originalOne]
    exact nativeCubicBaseChangeOfCurveEq_origin (universalCurve R)
      (algebraMap (CoordinateRing R) K) W rfl
  let P₀ := schemeHomOverComp g (Category.comp_id g) (universalIntrinsicFirst R)
  let Q₀ := schemeHomOverComp g (Category.comp_id g) (universalIntrinsicSecond R)
  have hb : G.IsDrinfeldBasisOver 3 g P₀ Q₀ :=
    (universalIntrinsic_isDrinfeldBasis R).test_natural G (𝟙 _) g g
      (Category.comp_id g) 3 (universalIntrinsicFirst R) (universalIntrinsicSecond R)
  have hbA : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _)
      (G.baseChangeLiftSection g P₀) (G.baseChangeLiftSection g Q₀) :=
    hb.actualBaseChange G g 3 P₀ Q₀
  have h3K : IsUnit (3 : K) := by
    have hm : algebraMap (CoordinateRing R) K (3 : CoordinateRing R) = (3 : K) :=
      map_natCast (algebraMap (CoordinateRing R) K) 3
    simpa only [hm] using! (coordinateThree_isUnit R).map (algebraMap (CoordinateRing R) K)
  obtain ⟨U,V,hUV,hU,hV⟩ := A.exists_geometric_prescribedBasis_of_pointedNativeIso
    W e he hp h3K (G.baseChangeLiftSection g P₀) (G.baseChangeLiftSection g Q₀) hbA r
  refine ⟨G.baseChangeProjectSection g U,G.baseChangeProjectSection g V,
    (G.isDrinfeldBasisOver_actualBaseChange_iff g (3^(r+1)) U V).mp hUV,?_,?_⟩
  · have hh := congrArg (G.baseChangeProjectSection g) hU
    change G.baseChangeProjectSection g
      ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (3^r) U) =
      G.baseChangeProjectSection g (G.baseChangeLiftSection g P₀) at hh
    rw [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift] at hh
    exact congrArg Subtype.val hh
  · have hh := congrArg (G.baseChangeProjectSection g) hV
    change G.baseChangeProjectSection g
      ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (3^r) V) =
      G.baseChangeProjectSection g (G.baseChangeLiftSection g Q₀) at hh
    rw [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift] at hh
    exact congrArg Subtype.val hh

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.universalGeometric_exists_prescribed_threePower_basis
