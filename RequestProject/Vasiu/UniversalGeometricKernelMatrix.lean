import RequestProject.Vasiu.GeometricResidualMatrixLowerIdentity
import RequestProject.Vasiu.DrinfeldReductionKernelSectionReadback
import RequestProject.Vasiu.UniversalGeometricCompatibleUpperBasis

/-! Unique actual reduction-kernel matrix between two geometric full bases
of the same universal family whose lowered markings agree. The native field
result is transported through the literal base change, not a supplied model. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem universalGeometric_existsUnique_kernel_matrix
    (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (h : n ∣ m)
    (hnunit : IsUnit (n : CoordinateRing R)) (hmunit : IsUnit (m : CoordinateRing R))
    (P Q P' Q' : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) (universalAbelianScheme R).hom)
    (hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver m _ P Q)
    (hb' : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver m _ P' Q')
    (hP : (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul _ (m/n) P' =
      (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul _ (m/n) P)
    (hQ : (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul _ (m/n) Q' =
      (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul _ (m/n) Q) :
    ∃! C : drinfeldReductionKernel h,
      (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver _ P Q
        (C.val.val 0 0).val (C.val.val 1 0).val = P' ∧
      (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver _ P Q
        (C.val.val 0 1).val (C.val.val 1 1).val = Q' := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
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
  letI : Etale (G.torsion m).hom := universalAbelianScheme_torsion_etale R m hmunit
  letI : Etale ((G.baseChange g).torsion n).hom :=
    MorphismProperty.of_isPullback (G.torsionStruct_baseChange_isPullback g n) inferInstance
  letI : Etale ((G.baseChange g).torsion m).hom :=
    MorphismProperty.of_isPullback (G.torsionStruct_baseChange_isPullback g m) inferInstance
  have hinj : Function.Injective (G.baseChangeProjectSection g) := by
    intro A B he
    apply Subtype.ext
    apply pullback.hom_ext
    · exact congrArg Subtype.val he
    · exact A.property.trans B.property.symm
  have hcol (A B C : SchemeHomOver g G.hom) (a b : ℕ) :
      (G.baseChange g).toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
        (G.baseChangeLiftSection g A) (G.baseChangeLiftSection g B) a b =
          G.baseChangeLiftSection g C ↔
      G.toAnthropicRelativeGroupLaw.linCombOver g A B a b = C := by
    rw [← hinj.eq_iff]
    simp only [RelativeGroupLaw.linCombOver,G.baseChangeProjectSection_mul,
      G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift]
  have hp : (G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n)
      (G.baseChangeLiftSection g P') =
        (G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) (G.baseChangeLiftSection g P) := by
    apply hinj
    simpa only [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift] using! hP
  have hq : (G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n)
      (G.baseChangeLiftSection g Q') =
        (G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) (G.baseChangeLiftSection g Q) := by
    apply hinj
    simpa only [G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift] using! hQ
  have hb0 := hb.actualBaseChange G g m P Q
  have hb1 := hb'.actualBaseChange G g m P' Q'
  obtain ⟨A,hA,huniq⟩ := (G.baseChange g).geometricBasis_existsUnique_residual_matrix
    (G.baseChangeLiftSection g P) (G.baseChangeLiftSection g Q) hb0 hm
    (G.baseChangeLiftSection g P') (G.baseChangeLiftSection g Q') hb1
  have hred := (G.baseChange g).geometricBasis_residual_matrix_reduces_one hn hm h
    (G.baseChangeLiftSection g P) (G.baseChangeLiftSection g Q)
    (G.baseChangeLiftSection g P') (G.baseChangeLiftSection g Q') hb0 A hA.1 hA.2 hp hq
  refine ⟨⟨A,hred⟩,⟨(hcol P Q P' _ _).mp hA.1,(hcol P Q Q' _ _).mp hA.2⟩,?_⟩
  intro C hC
  apply Subtype.ext
  exact huniq C.val ⟨(hcol P Q P' _ _).mpr hC.1,(hcol P Q Q' _ _).mpr hC.2⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.universalGeometric_existsUnique_kernel_matrix
