import RequestProject.Reuse.NormalOriginalSourceBaseChange
import Mathlib.Algebra.Module.Submodule.Equiv

noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)

include hQ hIJ hf

/-- The native tensor image of the original Hodge submodule is exactly the normal Hodge
submodule under the ambient base-change equivalence. No tensor inclusion is assumed injective. -/
theorem normalOriginalSourceTensorHodge_image :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)).map (normalOriginalSourceBaseChange A B f l t P e).toLinearMap =
      LinearMap.range (idealNormalInclusion B J l t) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  apply le_antisymm
  · intro v hv
    rcases Submodule.mem_map.mp hv with ⟨x, hx, hxe⟩
    rcases hx with ⟨z, rfl⟩
    subst v
    clear hv
    letI := f.toAlgebra
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul b q =>
      change normalOriginalSourceBaseChange A B f l t P e
        (ringHomTensorMap A B f Q P Q.subtype (ringHomTensorTmul A B f Q b q)) ∈ _
      rw [ringHomTensorMap_tmul, normalOriginalSourceBaseChange_tmul]
      exact Submodule.smul_mem _ b
        (normalOriginalSourceQReduction A B f I J l t P Q e hQ hIJ q).property
    | add z w hz hw =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hz hw
  · intro v hv
    obtain ⟨q, hq⟩ := normalOriginalSourceQReduction_surjective
      A B f I J l t P Q e hQ hIJ hf ⟨v,hv⟩
    apply Submodule.mem_map.mpr
    refine ⟨ringHomTensorTmul A B f P 1 (q:P), ?_, ?_⟩
    · exact ⟨ringHomTensorTmul A B f Q 1 q, rfl⟩
    · change normalOriginalSourceBaseChange A B f l t P e
        (ringHomTensorTmul A B f P 1 (q:P)) = v
      rw [normalOriginalSourceBaseChange_tmul, one_smul]
      exact congrArg Subtype.val hq

/-- Restriction of the ambient tensor equivalence to the actual image, not to tensor Q. -/
def normalOriginalSourceTensorHodgeEquiv :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) ≃ₗ[B] (LinearMap.range (idealNormalInclusion B J l t)) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  exact (normalOriginalSourceBaseChange A B f l t P e).ofSubmodules _ _
    (normalOriginalSourceTensorHodge_image A B f I J l t P Q e hQ hIJ hf)

/-- Literal original-Hodge generator readback for the native image equivalence. -/
theorem normalOriginalSourceTensorHodgeEquiv_tmul_one (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf
      ⟨ringHomTensorTmul A B f P 1 (q:P),
        ⟨ringHomTensorTmul A B f Q 1 q, rfl⟩⟩ =
      normalOriginalSourceQReduction A B f I J l t P Q e hQ hIJ q := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  apply Subtype.ext
  change normalOriginalSourceBaseChange A B f l t P e
    (ringHomTensorTmul A B f P 1 (q:P)) =
      normalOriginalSourceReduction A B f l t P e (q:P)
  rw [normalOriginalSourceBaseChange_tmul, one_smul]

end VasiuICM
