import RequestProject.Vasiu.SplitPrincipalAugmentationBaseChange
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Actual affine tensor-product pullback and its SAME base-changed section.
This does not identify the tensor chart with the whole original family or
assert an open cover. Literal parameter readback is included. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]
  [Algebra B C] [Algebra B D]

 theorem baseChangedPrincipalAugmentation_comp_left (σ : C →ₐ[B] B) :
    (baseChangedPrincipalAugmentation (D := D) σ).toRingHom.comp
      (algebraMap D (D ⊗[B] C)) = RingHom.id D := by
  apply RingHom.ext
  intro d
  exact (baseChangedPrincipalAugmentation (D := D) σ).commutes d

 theorem baseChangedPrincipalAugmentation_comp_right (σ : C →ₐ[B] B) :
    (baseChangedPrincipalAugmentation (D := D) σ).toRingHom.comp
      (Algebra.TensorProduct.includeRight : C →ₐ[B] D ⊗[B] C).toRingHom =
      (algebraMap B D).comp σ.toRingHom := by
  apply RingHom.ext
  intro c
  change baseChangedPrincipalAugmentation σ (1 ⊗ₜ[B] c : D ⊗[B] C) = _
  rw [baseChangedPrincipalAugmentation_tmul, one_mul]
  rfl

 theorem tensorChart_section_fst (σ : C →ₐ[B] B) :
    Spec.map (CommRingCat.ofHom (baseChangedPrincipalAugmentation (D := D) σ).toRingHom) ≫
      (pullbackSpecIso B D C).inv ≫ pullback.fst _ _ = 𝟙 (Spec (.of D)) := by
  rw [pullbackSpecIso_inv_fst', ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((baseChangedPrincipalAugmentation (D := D) σ).toRingHom.comp
      (algebraMap D (D ⊗[B] C)))) = _
  rw [baseChangedPrincipalAugmentation_comp_left]
  exact Scheme.Spec.map_id _

 theorem tensorChart_section_snd (σ : C →ₐ[B] B) :
    Spec.map (CommRingCat.ofHom (baseChangedPrincipalAugmentation (D := D) σ).toRingHom) ≫
      (pullbackSpecIso B D C).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom ((algebraMap B D).comp σ.toRingHom)) := by
  rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((baseChangedPrincipalAugmentation (D := D) σ).toRingHom.comp
      (Algebra.TensorProduct.includeRight : C →ₐ[B] D ⊗[B] C).toRingHom)) = _
  rw [baseChangedPrincipalAugmentation_comp_right]

 theorem tensorChart_parameter_readback (t : C) :
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : C →ₐ[B] D ⊗[B] C).toRingHom)).appTop
        ((Scheme.ΓSpecIso (.of C)).inv t) =
      (Scheme.ΓSpecIso (.of (D ⊗[B] C))).inv (1 ⊗ₜ[B] t) := by
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : C →ₐ[B] D ⊗[B] C).toRingHom)) t).symm
end VasiuICM
#print axioms VasiuICM.tensorChart_section_fst
#print axioms VasiuICM.tensorChart_section_snd
#print axioms VasiuICM.tensorChart_parameter_readback
