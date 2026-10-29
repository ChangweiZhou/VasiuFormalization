import RequestProject.Vasiu.IntrinsicDrinfeldBasisTestNaturality
import RequestProject.Vasiu.UniversalArbitraryGeometricDrinfeldBasis
import RequestProject.Vasiu.GeometricPrescribedThreeBasisAlignment
import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasisAffineTest
import RequestProject.Vasiu.IntegralUniversalIntrinsicDrinfeldBasis

/-! Actual prescribed lower-three bases at any invertible level divisible by three.
Both the seed and the prescribed sections live on the SAME original universal
family. Native Cartesian base change and projection preserve the full graph-ideal
basis and exact multiplication readbacks; no comparison or upper basis is supplied.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem universalGeometric_exists_prescribed_arbitrary_basis (n : ℕ) (hn : 2 ≤ n) (hthree : 3 ∣ n)
    (hnunit : IsUnit (n : CoordinateRing R)) :
    ∃ P Q : SchemeHomOver
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
        (universalAbelianScheme R).hom,
      (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver n
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) P Q ∧
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (n/3) P).val = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) ≫
          (universalIntrinsicFirst R).val ∧
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (n/3) Q).val = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) ≫
          (universalIntrinsicSecond R).val := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  letI : NeZero n := ⟨by omega⟩
  letI : IsSeparated G.hom := inferInstance
  letI : IsSeparated (G.baseChange g).hom := by
    change IsSeparated (pullback.snd G.hom g)
    infer_instance
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (G.baseChange g).hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd G.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _
      (projectiveCurveToBase_smoothOfRelativeDimension R)
  letI : Etale (G.torsion n).hom := universalAbelianScheme_torsion_etale R n hnunit
  letI : Etale (G.torsion 3).hom :=
    universalAbelianScheme_torsion_etale R 3 (coordinateThree_isUnit R)
  letI : Etale ((G.baseChange g).torsion n).hom :=
    MorphismProperty.of_isPullback (G.torsionStruct_baseChange_isPullback g n) inferInstance
  letI : Etale ((G.baseChange g).torsion 3).hom :=
    MorphismProperty.of_isPullback (G.torsionStruct_baseChange_isPullback g 3) inferInstance
  obtain ⟨P,Q,hPQ⟩ := universalAbelianScheme_exists_arbitrary_geometricBasis R n hnunit
    (algebraMap (CoordinateRing R) K)
  have hPQ' : (G.baseChange g).IsDrinfeldBasisOver n (𝟙 _)
      (G.baseChangeLiftSection g P) (G.baseChangeLiftSection g Q) :=
    hPQ.actualBaseChange G g n P Q
  let P₀ := schemeHomOverComp g (Category.comp_id g) (universalIntrinsicFirst R)
  let Q₀ := schemeHomOverComp g (Category.comp_id g) (universalIntrinsicSecond R)
  have hb : G.IsDrinfeldBasisOver 3 g P₀ Q₀ :=
    (universalIntrinsic_isDrinfeldBasis R).test_natural G (𝟙 _) g g
      (Category.comp_id g) 3 (universalIntrinsicFirst R) (universalIntrinsicSecond R)
  have hbA : (G.baseChange g).IsDrinfeldBasisOver 3 (𝟙 _)
      (G.baseChangeLiftSection g P₀) (G.baseChangeLiftSection g Q₀) :=
    hb.actualBaseChange G g 3 P₀ Q₀
  obtain ⟨U,V,hUV,hU,hV⟩ := (G.baseChange g).geometricBasis_exists_prescribed_three_alignment
    hn hthree (G.baseChangeLiftSection g P) (G.baseChangeLiftSection g Q)
    (G.baseChangeLiftSection g P₀) (G.baseChangeLiftSection g Q₀) hPQ' hbA
  refine ⟨G.baseChangeProjectSection g U,G.baseChangeProjectSection g V,
    (G.isDrinfeldBasisOver_actualBaseChange_iff g n U V).mp hUV,?_,?_⟩
  · have hh := congrArg (G.baseChangeProjectSection g) hU
    change G.baseChangeProjectSection g
      ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (n/3) U) =
      G.baseChangeProjectSection g (G.baseChangeLiftSection g P₀) at hh
    rw [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift] at hh
    exact congrArg Subtype.val hh
  · have hh := congrArg (G.baseChangeProjectSection g) hV
    change G.baseChangeProjectSection g
      ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (n/3) V) =
      G.baseChangeProjectSection g (G.baseChangeLiftSection g Q₀) at hh
    rw [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift] at hh
    exact congrArg Subtype.val hh

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.universalGeometric_exists_prescribed_arbitrary_basis
