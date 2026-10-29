import RequestProject.Vasiu.NativeMinimalOriginalBasisTransport
import RequestProject.Vasiu.NativeMinimalIntegralShortNormalForm

/-! From a minimal elliptic equation with its original full marking, produce
an integral short equation, its exact generic variable-change comparison,
native minimality and the transported full marking. No good reduction or
ellipticity of the integral coefficient-ring model is presumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra WeierstrassCurve
namespace VasiuICM.WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Invertible (2 : R)] [Invertible (3 : R)]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal R W]

theorem exists_integralShort_minimal_full_basis
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3 (𝟙 _) P Q) :
    ∃ V : WeierstrassCurve R, V.IsShortNF ∧
      ∃ C : VariableChange K,
        V.baseChange K = C • W ∧ IsMinimal R (C • W) ∧
        ∃ P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
            (projectiveCommGroupScheme (C • W)).hom,
          (projectiveCommGroupScheme (C • W)).IsDrinfeldBasisOver 3 (𝟙 _) P' Q' ∧
          P'.val ≫ projectiveVariableChange W C = P.val ∧
          Q'.val ≫ projectiveVariableChange W C = Q.val := by
  let Wi := integralModel R W
  let V := Wi.toShortNF • Wi
  let C := Wi.toShortNF.map (algebraMap R K)
  have hi : Wi.baseChange K = W := baseChange_integralModel_eq R W
  have heq : V.baseChange K = C • W := by
    change (Wi.toShortNF • Wi).map (algebraMap R K) = C • W
    rw [← map_variableChange]
    exact congrArg (fun Z => C • Z) hi
  letI : IsMinimal R (Wi.baseChange K) := by
    rw [hi]
    infer_instance
  have hmin : IsMinimal R (V.baseChange K) :=
    nativeMinimal_integralShortNormalForm R Wi
  rw [heq] at hmin
  refine ⟨V, ?_, C, heq, hmin, ?_⟩
  · change (Wi.toShortNF • Wi).IsShortNF
    infer_instance
  · exact exists_variableChange_basis_with_readback W C P Q hb

#print axioms exists_integralShort_minimal_full_basis
end VasiuICM.WeierstrassCubic
