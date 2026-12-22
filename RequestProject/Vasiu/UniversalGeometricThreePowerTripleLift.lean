import RequestProject.Vasiu.GeometricTripleBasisPointedIsoTransport
import RequestProject.Vasiu.NativeCubicBaseChangeOfCurveEq
import RequestProject.Vasiu.OriginalNativeCoefficientRestrictionSections
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift
import RequestProject.Vasiu.UniversalPrescribedThreePowerAlgebraChoice

/-! Every actual higher basis over a geometric coefficient specialization
lifts to the next level on the SAME universal family, with exact previous
generators recovered by multiplication by three. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem universalGeometric_exists_threePower_triple_lift (r : ℕ)
    (P₀ Q₀ : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
      (universalAbelianScheme R).hom)
    (hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+1))
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) P₀ Q₀) :
    ∃ P Q : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
      (universalAbelianScheme R).hom,
      (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+2))
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) P Q ∧
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ 3 P).val = P₀.val ∧
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ 3 Q).val = Q₀.val := by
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
  have hbA : A.toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+1)) (𝟙 _)
      (G.baseChangeLiftSection g P₀) (G.baseChangeLiftSection g Q₀) :=
    hb.actualBaseChange G g (3^(r+1)) P₀ Q₀
  have h3K : IsUnit (3 : K) := by
    have hm : algebraMap (CoordinateRing R) K (3 : CoordinateRing R) = (3 : K) :=
      map_natCast (algebraMap (CoordinateRing R) K) 3
    simpa only [hm] using! (coordinateThree_isUnit R).map (algebraMap (CoordinateRing R) K)
  have hn : 2 ≤ 3^(r+1) := by
    have hpos : 0 < (3:ℕ)^r := pow_pos (by norm_num) _
    rw [pow_succ]
    omega
  have hd : 3 ∣ 3^(r+1) := ⟨3^r,by rw [pow_succ]; ac_rfl⟩
  have hunit : IsUnit ((3^(r+1):ℕ):K) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using! h3K.pow (r+1)
  obtain ⟨U,V,hUV,hU,hV⟩ := A.exists_geometric_tripleBasis_of_pointedNativeIso
    W e he hp (3^(r+1)) hn hd h3K hunit
    (G.baseChangeLiftSection g P₀) (G.baseChangeLiftSection g Q₀) hbA
  have hUV' : A.toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+2)) (𝟙 _) U V := by
    simpa only [pow_succ,Nat.mul_comm] using! hUV
  refine ⟨G.baseChangeProjectSection g U,G.baseChangeProjectSection g V,
    (G.isDrinfeldBasisOver_actualBaseChange_iff g (3^(r+2)) U V).mp hUV',?_,?_⟩
  · have hh := congrArg (G.baseChangeProjectSection g) hU
    change G.baseChangeProjectSection g
      ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 U) =
      G.baseChangeProjectSection g (G.baseChangeLiftSection g P₀) at hh
    rw [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift] at hh
    exact congrArg Subtype.val hh
  · have hh := congrArg (G.baseChangeProjectSection g) hV
    change G.baseChangeProjectSection g
      ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 V) =
      G.baseChangeProjectSection g (G.baseChangeLiftSection g Q₀) at hh
    rw [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift] at hh
    exact congrArg Subtype.val hh

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.universalGeometric_exists_threePower_triple_lift
