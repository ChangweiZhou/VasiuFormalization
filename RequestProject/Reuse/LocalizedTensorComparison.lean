import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Maps

/- Two-leg localization/tensor comparison. There is NO
C-algebra structure on L: C=D[1/s], K=L[1/image(s)], and B is a C-algebra.
All algebra towers stated below are the genuine existing localization legs. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace VasiuICM.LocalizedTensor
variable (D C L K B : Type*) [CommRing D] [CommRing C] [CommRing L]
  [CommRing K] [CommRing B]
  [Algebra D C] [Algebra D L] [Algebra D B] [Algebra C B] [IsScalarTower D C B]
  [Algebra L K] [Algebra D K] [IsScalarTower D L K]
  [Algebra C K] [IsScalarTower D C K]
  (s : D) [locC : IsLocalization.Away s C]
  [locK : IsLocalization.Away (algebraMap D L s) K]

/-- The canonical forward map, retaining both original tensor legs. -/
def forward (_s : D) : L ⊗[D] B →ₐ[D] K ⊗[C] B :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : K →ₐ[C] K ⊗[C] B).restrictScalars D).comp
      (Algebra.algHom D L K))
    ((Algebra.TensorProduct.includeRight : B →ₐ[C] K ⊗[C] B).restrictScalars D)
    (fun _ _ => Commute.all _ _)

@[simp] theorem forward_tmul (l : L) (b : B) :
    forward D C L K B s (l ⊗ₜ[D] b) = algebraMap L K l ⊗ₜ[C] b := by
  simp [forward, Algebra.algHom]

/-- C acts on the source through B, not through L. -/
def sourceCAlgebra : Algebra C (L ⊗[D] B) :=
  ((Algebra.TensorProduct.includeRight : B →ₐ[D] L ⊗[D] B).toRingHom.comp
    (algebraMap C B)).toAlgebra

include locC in
private theorem image_s_unit :
    IsUnit ((Algebra.TensorProduct.includeLeft : L →ₐ[D] L ⊗[D] B) (algebraMap D L s)) := by
  have h := (IsLocalization.Away.algebraMap_isUnit (S := C) s).map
    (((Algebra.TensorProduct.includeRight : B →ₐ[D] L ⊗[D] B).toRingHom).comp
      (algebraMap C B))
  change IsUnit ((Algebra.TensorProduct.includeRight : B →ₐ[D] L ⊗[D] B)
    (algebraMap C B (algebraMap D C s))) at h
  rw [← IsScalarTower.algebraMap_apply D C B, AlgHom.commutes] at h
  simpa only [AlgHom.commutes] using! h

def localizedLeft : K →+* L ⊗[D] B :=
  IsLocalization.Away.lift (algebraMap D L s) (image_s_unit D C L B s)

@[simp] theorem localizedLeft_numerator (l : L) :
    localizedLeft D C L K B s (algebraMap L K l) =
      (Algebra.TensorProduct.includeLeft : L →ₐ[D] L ⊗[D] B) l :=
  IsLocalization.Away.lift_eq _ _ _

private theorem localizedLeft_C (c : C) :
    localizedLeft D C L K B s (algebraMap C K c) =
      (Algebra.TensorProduct.includeRight : B →ₐ[D] L ⊗[D] B) (algebraMap C B c) := by
  have h : (localizedLeft D C L K B s).comp (algebraMap C K) =
      (Algebra.TensorProduct.includeRight : B →ₐ[D] L ⊗[D] B).toRingHom.comp
        (algebraMap C B) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext
    intro d
    change localizedLeft D C L K B s (algebraMap C K (algebraMap D C d)) =
      (Algebra.TensorProduct.includeRight : B →ₐ[D] L ⊗[D] B)
        (algebraMap C B (algebraMap D C d))
    rw [← IsScalarTower.algebraMap_apply D C K,
      IsScalarTower.algebraMap_apply D L K,localizedLeft_numerator,
      ← IsScalarTower.algebraMap_apply D C B]
    rw [AlgHom.commutes,AlgHom.commutes]
  exact DFunLike.congr_fun h c

def inverse : K ⊗[C] B →+* L ⊗[D] B := by
  letI := sourceCAlgebra D C L B
  let f : K →ₐ[C] L ⊗[D] B :=
    { localizedLeft D C L K B s with commutes' := localizedLeft_C D C L K B s }
  let g : B →ₐ[C] L ⊗[D] B :=
    { (Algebra.TensorProduct.includeRight : B →ₐ[D] L ⊗[D] B).toRingHom with
      commutes' := fun _ => rfl }
  exact (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom

@[simp] theorem inverse_tmul (k : K) (b : B) :
    inverse D C L K B s (k ⊗ₜ[C] b) =
      localizedLeft D C L K B s k *
        (Algebra.TensorProduct.includeRight : B →ₐ[D] L ⊗[D] B) b := by
  simp [inverse]

private theorem forward_localizedLeft (k : K) :
    forward D C L K B s (localizedLeft D C L K B s k) =
      (Algebra.TensorProduct.includeLeft : K →ₐ[C] K ⊗[C] B) k := by
  have h : (forward D C L K B s).toRingHom.comp (localizedLeft D C L K B s) =
      (Algebra.TensorProduct.includeLeft : K →ₐ[C] K ⊗[C] B).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap D L s))
    apply RingHom.ext
    intro l
    change forward D C L K B s (localizedLeft D C L K B s (algebraMap L K l)) = _
    rw [localizedLeft_numerator]
    exact forward_tmul D C L K B s l 1
  exact DFunLike.congr_fun h k

/-- The exact underlying ring equivalence, with both scalar legs below. -/
def comparison : L ⊗[D] B ≃+* K ⊗[C] B :=
  RingEquiv.ofRingHom (forward D C L K B s).toRingHom (inverse D C L K B s)
    (by
      apply RingHom.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul k b =>
        change forward D C L K B s (inverse D C L K B s (k ⊗ₜ[C] b)) = k ⊗ₜ[C] b
        rw [inverse_tmul, map_mul, forward_localizedLeft]
        change (k ⊗ₜ[C] (1:B)) * forward D C L K B s ((1:L) ⊗ₜ[D] b) = _
        rw [forward_tmul]
        simp
      | add x y hx hy => simp only [RingHom.comp_apply,map_add,hx,hy])
    (by
      apply RingHom.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul l b => simp [forward_tmul,inverse_tmul,localizedLeft_numerator]
      | add x y hx hy => simp only [RingHom.comp_apply,map_add,hx,hy])

@[simp] theorem comparison_tmul (l : L) (b : B) :
    comparison D C L K B s (l ⊗ₜ[D] b) = algebraMap L K l ⊗ₜ[C] b :=
  forward_tmul D C L K B s l b

@[simp] theorem comparison_left (l : L) :
    comparison D C L K B s ((Algebra.TensorProduct.includeLeft : L →ₐ[D] L ⊗[D] B) l) =
      (Algebra.TensorProduct.includeLeft : K →ₐ[C] K ⊗[C] B) (algebraMap L K l) :=
  comparison_tmul D C L K B s l 1

@[simp] theorem comparison_right (b : B) :
    comparison D C L K B s ((Algebra.TensorProduct.includeRight : B →ₐ[D] L ⊗[D] B) b) =
      (Algebra.TensorProduct.includeRight : B →ₐ[C] K ⊗[C] B) b := by
  simpa using! comparison_tmul D C L K B s 1 b
end VasiuICM.LocalizedTensor
#print axioms VasiuICM.LocalizedTensor.comparison
#print axioms VasiuICM.LocalizedTensor.comparison_left
#print axioms VasiuICM.LocalizedTensor.comparison_right
