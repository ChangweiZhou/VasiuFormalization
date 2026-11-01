import RequestProject.Reuse.LocalizedTensorComparisonLinear
import RequestProject.Reuse.LocalizedTensorScalarAction

/- Final atlas tensor comparison for the SAME raw stage
ring T⊗D B, with the genuine E=T[1/s]-action. No C→L map is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace VasiuICM.LocalizedTensor
variable (D C T E L K B : Type*) [CommRing D] [CommRing C] [CommRing T]
  [CommRing E] [CommRing L] [CommRing K] [CommRing B]
  [Algebra D C] [Algebra D T] [Algebra D B] [Algebra C B] [IsScalarTower D C B]
  [Algebra T E] [Algebra D E] [IsScalarTower D T E]
  [Algebra C E] [IsScalarTower D C E]
  [Algebra D L] [Algebra T L] [IsScalarTower D T L]
  [Algebra L K] [Algebra T K] [IsScalarTower T L K]
  [Algebra D K] [IsScalarTower D L K] [IsScalarTower D T K]
  [Algebra C K] [IsScalarTower D C K]
  [Algebra E K] [IsScalarTower T E K]
  (s : D) [IsLocalization.Away s C]
  [IsLocalization.Away (algebraMap D T s) E]
  [IsLocalization.Away (algebraMap D L s) K]

variable [Algebra E (T ⊗[D] B)] [IsScalarTower T E (T ⊗[D] B)]
local instance atlasFullKLocalization :
    IsLocalization.Away (algebraMap T L (algebraMap D T s)) K := by
  rw [← IsScalarTower.algebraMap_apply D T L]
  infer_instance

/-- Raw coefficient readback into the unlocalized full tensor. -/
def rawCoefficientMap : T ⊗[D] B →ₐ[D] L ⊗[D] B :=
  Algebra.TensorProduct.map (Algebra.algHom D T L) (AlgHom.id D B)

/-- Exactly comm, inverse localized comparison, cancellation, comparison. -/
def atlasComparison : (T ⊗[D] B) ⊗[E] K ≃+* K ⊗[C] B :=
  (Algebra.TensorProduct.comm E (T ⊗[D] B) K).toRingEquiv |>.trans
    ((comparison T E L K (T ⊗[D] B) (algebraMap D T s)).symm.trans
      ((Algebra.TensorProduct.cancelBaseChange D T L L B).toRingEquiv.trans
        (comparison D C L K B s)))

private theorem intermediate_symm_right (x : T ⊗[D] B) :
    (comparison T E L K (T ⊗[D] B) (algebraMap D T s)).symm
      ((1 : K) ⊗ₜ[E] x) = (1 : L) ⊗ₜ[T] x := by
  apply (comparison T E L K (T ⊗[D] B) (algebraMap D T s)).injective
  rw [RingEquiv.apply_symm_apply]
  symm
  exact comparison_right T E L K (T ⊗[D] B) (algebraMap D T s) x

/-- First tensor leg is the literal raw coefficient map followed by the
full localization comparison. -/
theorem atlasComparison_left (x : T ⊗[D] B) :
    atlasComparison D C T E L K B s (x ⊗ₜ[E] (1 : K)) =
      comparison D C L K B s (rawCoefficientMap D T L B x) := by
  change comparison D C L K B s
    (Algebra.TensorProduct.cancelBaseChange D T L L B
      ((comparison T E L K (T ⊗[D] B) (algebraMap D T s)).symm (1 ⊗ₜ[E] x))) = _
  rw [intermediate_symm_right]
  congr 1
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t b => simp [rawCoefficientMap,Algebra.smul_def,Algebra.algHom]
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]

private theorem intermediate_symm_numerator (l : L) :
    (comparison T E L K (T ⊗[D] B) (algebraMap D T s)).symm
      (algebraMap L K l ⊗ₜ[E] (1 : T ⊗[D] B)) = l ⊗ₜ[T] (1 : T ⊗[D] B) := by
  apply (comparison T E L K (T ⊗[D] B) (algebraMap D T s)).injective
  rw [RingEquiv.apply_symm_apply]
  symm
  exact comparison_left T E L K (T ⊗[D] B) (algebraMap D T s) l

/-- The second leg is the exact K scalar map, not an unspecified equivalence. -/
theorem atlasComparison_right (k : K) :
    atlasComparison D C T E L K B s ((1 : T ⊗[D] B) ⊗ₜ[E] k) =
      (Algebra.TensorProduct.includeLeft : K →ₐ[C] K ⊗[C] B) k := by
  have h : (atlasComparison D C T E L K B s).toRingHom.comp
      (Algebra.TensorProduct.includeRight : K →ₐ[E] (T ⊗[D] B) ⊗[E] K).toRingHom =
      (Algebra.TensorProduct.includeLeft : K →ₐ[C] K ⊗[C] B).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap D L s))
    apply RingHom.ext
    intro l
    change comparison D C L K B s
      (Algebra.TensorProduct.cancelBaseChange D T L L B
        ((comparison T E L K (T ⊗[D] B) (algebraMap D T s)).symm
          (algebraMap L K l ⊗ₜ[E] (1 : T ⊗[D] B)))) = _
    rw [intermediate_symm_numerator]
    change comparison D C L K B s
      (Algebra.TensorProduct.cancelBaseChange D T L L B
        (l ⊗ₜ[T] ((1 : T) ⊗ₜ[D] (1 : B)))) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul,one_smul]
    exact comparison_left D C L K B s l
  exact DFunLike.congr_fun h k
end VasiuICM.LocalizedTensor
#print axioms VasiuICM.LocalizedTensor.atlasComparison
#print axioms VasiuICM.LocalizedTensor.atlasComparison_left
#print axioms VasiuICM.LocalizedTensor.atlasComparison_right
