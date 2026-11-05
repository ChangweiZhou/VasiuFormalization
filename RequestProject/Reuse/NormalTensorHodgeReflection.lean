import RequestProject.Reuse.NormalTensorEnlargedHodgeTargetChange
noncomputable section
namespace VasiuICM
universe uA uB uC uL uT uP uU uV
variable (A : Type uA) (B : Type uB) (C : Type uC)
  [CommRing A] [CommRing B] [CommRing C]
  (f : A →+* B) (g : B →+* C) (h : A →+* C)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (I : Ideal A) (J : Ideal B) (K : Ideal C) (Q : Submodule A P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J) (hIK : I ≤ Ideal.comap h K)
  (hJK : J ≤ Ideal.comap g K)
include hQ hIJ hIK hJK in
theorem normalTensorTargetChange_hodge_mem_iff (hreflect : ∀ b : B, g b ∈ K → b ∈ J) :
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  ∀ z : ringHomTensorCarrier A B f P,
    normalTensorTargetChange A B C f g h l t P e z ∈ (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) ↔ z ∈ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  intro z
  have memB (x : ringHomTensorCarrier A B f P) : x ∈ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) ↔
      normalOriginalSourceBaseChange A B f l t P e x ∈ LinearMap.range (idealNormalInclusion B J l t) := by
    rw [← normalTensorEnlargedHodge_native A B f I J l t P Q e hQ hIJ]
    constructor
    · intro hx
      exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    · intro hx
      obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hx
      exact (normalOriginalSourceBaseChange A B f l t P e).injective heq ▸ hy
  have memC (x : ringHomTensorCarrier A C h P) : x ∈ (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) ↔
      normalOriginalSourceBaseChange A C h l t P e x ∈ LinearMap.range (idealNormalInclusion C K l t) := by
    rw [← normalTensorEnlargedHodge_native A C h I K l t P Q e hQ hIK]
    constructor
    · intro hx
      exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    · intro hx
      obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hx
      exact (normalOriginalSourceBaseChange A C h l t P e).injective heq ▸ hy
  rw [memC, memB]
  simp only [normalTensorTargetChange, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rw [idealNormalInclusion_mem_iff, idealNormalInclusion_mem_iff]
  constructor
  · intro hz i
    exact hreflect _ (hz i)
  · intro hz i
    exact hJK (hz i)

variable (U : Type uU) (V : Type uV) [CommRing U] [CommRing V]
  (cB : B →+* U) (cC : C →+* V) (κ : U →+* V)
  (hκ : Function.Injective κ) (hc : cC.comp g = κ.comp cB)
  (hIB : I ≤ Ideal.comap f (RingHom.ker cB))
  (hIC : I ≤ Ideal.comap h (RingHom.ker cC))

include hQ hIB hIC hκ hc in
theorem normalTensorTargetChange_zero_kernel_hodge_mem_iff :
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  ∀ z : ringHomTensorCarrier A B f P,
    normalTensorTargetChange A B C f g h l t P e z ∈ (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ (RingHom.ker cC) • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) ↔ z ∈ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ (RingHom.ker cB) • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  apply normalTensorTargetChange_hodge_mem_iff A B C f g h l t P e I
    (RingHom.ker cB) (RingHom.ker cC) Q hQ hIB hIC
  · intro b hb
    change cC (g b) = 0
    have hh := congrArg (fun r : B →+* V => r b) hc
    change cC (g b) = κ (cB b) at hh
    exact hh.trans ((congrArg κ hb).trans (map_zero κ))
  · intro b hb
    change cB b = 0
    apply hκ
    have hh := congrArg (fun r : B →+* V => r b) hc
    change cC (g b) = κ (cB b) at hh
    exact hh.symm.trans (hb.trans (map_zero κ).symm)

end VasiuICM
set_option pp.universes true
#check @VasiuICM.normalTensorTargetChange_hodge_mem_iff
#print axioms VasiuICM.normalTensorTargetChange_hodge_mem_iff
#check @VasiuICM.normalTensorTargetChange_zero_kernel_hodge_mem_iff
#print axioms VasiuICM.normalTensorTargetChange_zero_kernel_hodge_mem_iff
