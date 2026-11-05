import RequestProject.Reuse.RingHomTensorFlatten
import RequestProject.Reuse.NormalTensorEnlargedHodge
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uT uL uN uP
variable (R : Type uR) (S : Type uS) (T : Type uT)
  [CommRing R] [CommRing S] [CommRing T]
  (i : R →+* S) (j : S →+* T)
  (l : Type uL) (n : Type uN) [Fintype l] [Fintype n]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (n → R)) ≃ₗ[R] P)

theorem ringHomTensorFlatten_normalCoordinates :
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorAddCommGroup R T (j.comp i) P
  letI := ringHomTensorTargetModule R T (j.comp i) P
  ∀ z : (ringHomTensorCarrier S T j (ringHomTensorCarrier R S i P)), (normalOriginalSourceBaseChange R T (j.comp i) l n P e) (ringHomTensorFlatten R S T i j P z) = (normalOriginalSourceBaseChange S T j l n (ringHomTensorCarrier R S i P) (normalOriginalSourceBaseChange R S i l n P e).symm) z := by
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorAddCommGroup R T (j.comp i) P
  letI := ringHomTensorTargetModule R T (j.comp i) P
  intro z
  letI := j.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v y =>
    letI := i.toAlgebra
    induction y using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul w x =>
      change normalOriginalSourceBaseChange R T (j.comp i) l n P e
        (ringHomTensorFlatten R S T i j P (ringHomTensorTmul S T j (ringHomTensorCarrier R S i P) v (ringHomTensorTmul R S i P w x))) =
        normalOriginalSourceBaseChange S T j l n (ringHomTensorCarrier R S i P)
          (normalOriginalSourceBaseChange R S i l n P e).symm
          (ringHomTensorTmul S T j (ringHomTensorCarrier R S i P) v (ringHomTensorTmul R S i P w x))
      rw [ringHomTensorFlatten_tmul, normalOriginalSourceBaseChange_tmul,
        normalOriginalSourceBaseChange_tmul]
      change (j w * v) • finiteCoordinateReduction R T (j.comp i) l n (e.symm x) =
        v • finiteCoordinateReduction S T j l n
          (normalOriginalSourceBaseChange R S i l n P e (ringHomTensorTmul R S i P w x))
      rw [normalOriginalSourceBaseChange_tmul]
      apply Prod.ext <;> funext a <;>
        simp [finiteCoordinateReduction, normalOriginalSourceReduction, map_mul, mul_comm, mul_left_comm]

variable (I : Ideal R) (J : Ideal S) (K : Ideal T) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l n))
  (hIJ : I ≤ Ideal.comap i J) (hJK : J ≤ Ideal.comap j K)

include hQ hIJ hJK in
theorem ringHomTensorFlatten_enlargedHodge_mem_iff :
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorAddCommGroup R T (j.comp i) P
  letI := ringHomTensorTargetModule R T (j.comp i) P
  letI := ringHomTensorAddCommGroup R S i Q
  letI := ringHomTensorTargetModule R S i Q
  letI := ringHomTensorAddCommGroup R T (j.comp i) Q
  letI := ringHomTensorTargetModule R T (j.comp i) Q
  let QS : Submodule S (ringHomTensorCarrier R S i P) := (LinearMap.range (ringHomTensorMap R S i Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S i P)))
  letI := ringHomTensorAddCommGroup S T j QS
  letI := ringHomTensorTargetModule S T j QS
  ∀ z : (ringHomTensorCarrier S T j (ringHomTensorCarrier R S i P)), ringHomTensorFlatten R S T i j P z ∈ (LinearMap.range (ringHomTensorMap R T (j.comp i) Q P Q.subtype) ⊔ K • (⊤ : Submodule T (ringHomTensorCarrier R T (j.comp i) P))) ↔ z ∈ (LinearMap.range (ringHomTensorMap S T j QS (ringHomTensorCarrier R S i P) QS.subtype) ⊔ K • (⊤ : Submodule T (ringHomTensorCarrier S T j (ringHomTensorCarrier R S i P)))) := by
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorAddCommGroup R T (j.comp i) P
  letI := ringHomTensorTargetModule R T (j.comp i) P
  letI := ringHomTensorAddCommGroup R S i Q
  letI := ringHomTensorTargetModule R S i Q
  letI := ringHomTensorAddCommGroup R T (j.comp i) Q
  letI := ringHomTensorTargetModule R T (j.comp i) Q
  let QS : Submodule S (ringHomTensorCarrier R S i P) := (LinearMap.range (ringHomTensorMap R S i Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S i P)))
  letI := ringHomTensorAddCommGroup S T j QS
  letI := ringHomTensorTargetModule S T j QS
  dsimp only
  intro z
  have hIK : I ≤ Ideal.comap (j.comp i) K := fun x hx => hJK (hIJ hx)
  have memS (x : (ringHomTensorCarrier R S i P)) : x ∈ QS ↔ (normalOriginalSourceBaseChange R S i l n P e) x ∈ LinearMap.range (idealNormalInclusion S J l n) := by
    change x ∈ (LinearMap.range (ringHomTensorMap R S i Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S i P))) ↔ _
    rw [← normalTensorEnlargedHodge_native R S i I J l n P Q e hQ hIJ]
    constructor
    · intro hx
      exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    · intro hx
      obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hx
      exact (normalOriginalSourceBaseChange R S i l n P e).injective heq ▸ hy
  have hQS : QS.comap (normalOriginalSourceBaseChange R S i l n P e).symm.toLinearMap = LinearMap.range (idealNormalInclusion S J l n) := by
    ext v
    change (normalOriginalSourceBaseChange R S i l n P e).symm v ∈ QS ↔ _
    rw [memS, LinearEquiv.apply_symm_apply]
  have memFlat (x : (ringHomTensorCarrier R T (j.comp i) P)) : x ∈ (LinearMap.range (ringHomTensorMap R T (j.comp i) Q P Q.subtype) ⊔ K • (⊤ : Submodule T (ringHomTensorCarrier R T (j.comp i) P))) ↔ (normalOriginalSourceBaseChange R T (j.comp i) l n P e) x ∈ LinearMap.range (idealNormalInclusion T K l n) := by
    rw [← normalTensorEnlargedHodge_native R T (j.comp i) I K l n P Q e hQ hIK]
    constructor
    · intro hx
      exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    · intro hx
      obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hx
      exact (normalOriginalSourceBaseChange R T (j.comp i) l n P e).injective heq ▸ hy
  have memNested (x : (ringHomTensorCarrier S T j (ringHomTensorCarrier R S i P))) : x ∈ (LinearMap.range (ringHomTensorMap S T j QS (ringHomTensorCarrier R S i P) QS.subtype) ⊔ K • (⊤ : Submodule T (ringHomTensorCarrier S T j (ringHomTensorCarrier R S i P)))) ↔ (normalOriginalSourceBaseChange S T j l n (ringHomTensorCarrier R S i P) (normalOriginalSourceBaseChange R S i l n P e).symm) x ∈ LinearMap.range (idealNormalInclusion T K l n) := by
    rw [← normalTensorEnlargedHodge_native S T j J K l n (ringHomTensorCarrier R S i P) QS (normalOriginalSourceBaseChange R S i l n P e).symm hQS hJK]
    constructor
    · intro hx
      exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    · intro hx
      obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hx
      exact (normalOriginalSourceBaseChange S T j l n (ringHomTensorCarrier R S i P) (normalOriginalSourceBaseChange R S i l n P e).symm).injective heq ▸ hy
  rw [memFlat, memNested, ringHomTensorFlatten_normalCoordinates R S T i j l n P e z]

end VasiuICM
set_option pp.universes true
#check @VasiuICM.ringHomTensorFlatten_normalCoordinates
#print axioms VasiuICM.ringHomTensorFlatten_normalCoordinates
#check @VasiuICM.ringHomTensorFlatten_enlargedHodge_mem_iff
#print axioms VasiuICM.ringHomTensorFlatten_enlargedHodge_mem_iff
