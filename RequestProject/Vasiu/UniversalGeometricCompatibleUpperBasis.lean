import RequestProject.Vasiu.UniversalArbitraryGeometricDrinfeldBasis
import RequestProject.Vasiu.GeometricCompatibleDrinfeldBasis
import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasisAffineTest

/-! Genuine compatible upper bases over a geometric coefficient point of the
SAME universal family. Only the lower basis is supplied; the upper seed and
matrix lift are constructed, and exact native section equalities are retained. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem universalGeometric_exists_compatible_upper_basis
    (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (h : n ∣ m)
    (hnunit : IsUnit (n : CoordinateRing R)) (hmunit : IsUnit (m : CoordinateRing R))
    (A B : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
      (universalAbelianScheme R).hom)
    (hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver n
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) A B) :
    ∃ U V : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
      (universalAbelianScheme R).hom,
      (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver m
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) U V ∧
      (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (m/n) U = A ∧
      (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (m/n) V = B := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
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
  letI : Etale (G.torsion m).hom :=
    universalAbelianScheme_torsion_etale R m hmunit
  letI : Etale ((G.baseChange g).torsion n).hom :=
    MorphismProperty.of_isPullback (G.torsionStruct_baseChange_isPullback g n) inferInstance
  letI : Etale ((G.baseChange g).torsion m).hom :=
    MorphismProperty.of_isPullback (G.torsionStruct_baseChange_isPullback g m) inferInstance
  obtain ⟨P,Q,hPQ⟩ := universalAbelianScheme_exists_arbitrary_geometricBasis R m hmunit
    (algebraMap (CoordinateRing R) K)
  have hPQ' : (G.baseChange g).IsDrinfeldBasisOver m (𝟙 _)
      (G.baseChangeLiftSection g P) (G.baseChangeLiftSection g Q) :=
    hPQ.actualBaseChange G g m P Q
  have hb' : (G.baseChange g).IsDrinfeldBasisOver n (𝟙 _)
      (G.baseChangeLiftSection g A) (G.baseChangeLiftSection g B) :=
    hb.actualBaseChange G g n A B
  obtain ⟨U,V,hUV,hU,hV⟩ := (G.baseChange g).geometricBasis_exists_compatible_upper
    hn hm h (G.baseChangeLiftSection g P) (G.baseChangeLiftSection g Q)
    (G.baseChangeLiftSection g A) (G.baseChangeLiftSection g B) hPQ' hb'
  refine ⟨G.baseChangeProjectSection g U,G.baseChangeProjectSection g V,
    (G.isDrinfeldBasisOver_actualBaseChange_iff g m U V).mp hUV,?_,?_⟩
  · have hh := congrArg (G.baseChangeProjectSection g) hU
    change G.baseChangeProjectSection g
      ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) U) =
      G.baseChangeProjectSection g (G.baseChangeLiftSection g A) at hh
    simpa only [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift] using! hh
  · have hh := congrArg (G.baseChangeProjectSection g) hV
    change G.baseChangeProjectSection g
      ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) V) =
      G.baseChangeProjectSection g (G.baseChangeLiftSection g B) at hh
    simpa only [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift] using! hh

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.universalGeometric_exists_compatible_upper_basis
