import RequestProject.Reuse.NormalTensorEnlargedOperatorSquares
import RequestProject.Reuse.NormalOriginalSourceTensorHodgeSemilinearTargetExt

noncomputable section
namespace VasiuICM
universe uA uB uC uP uN
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (J : Ideal B) (P : Type uP) [AddCommGroup P] [Module A P] (Q : Submodule A P)
  (C : Type uC) [CommRing C] (N : Type uN) [AddCommGroup N] [Module C N] (τ : B →+* C)

/-- Generator uniqueness on the actual enlarged tensor Hodge submodule. -/
theorem normalTensorEnlargedDivided_target_ext :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (d1 d2 : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₛₗ[τ] N),
      (∀ q : Q, d1 (normalTensorEnlargedHodgeGenerator A B f J P Q q) =
        d2 (normalTensorEnlargedHodgeGenerator A B f J P Q q)) →
      (∀ (a : J) (v : ringHomTensorCarrier A B f P)
        (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))),
        (q : ringHomTensorCarrier A B f P) = (a:B) • v → d1 q = d2 q) →
      d1 = d2 := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro d1 d2 hg hi
  let L := LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)
  let H := L ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))
  let incl : L →ₗ[B] H := Submodule.inclusion le_sup_left
  have he : d1.comp incl = d2.comp incl := by
    apply normalOriginalSourceTensorHodgeSemilinearTarget_ext_generator A B f P C N τ Q
    intro q
    exact hg q
  have hl : ∀ x (hx : x ∈ L) (hh : x ∈ H), d1 ⟨x,hh⟩ = d2 ⟨x,hh⟩ := by
    intro x hx hh
    exact LinearMap.congr_fun he ⟨x,hx⟩
  have hr : ∀ x (hx : x ∈ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))
      (hh : x ∈ H), d1 ⟨x,hh⟩ = d2 ⟨x,hh⟩ := by
    intro x hx
    refine Submodule.smul_induction_on' hx ?_ ?_
    · intro a ha v hv hh
      exact hi ⟨a,ha⟩ v ⟨a • v,hh⟩ rfl
    · intro x hx y hy ihx ihy hh
      have hxH : x ∈ H := Submodule.mem_sup_right hx
      have hyH : y ∈ H := Submodule.mem_sup_right hy
      change d1 (⟨x,hxH⟩ + ⟨y,hyH⟩) = d2 (⟨x,hxH⟩ + ⟨y,hyH⟩)
      rw [map_add,map_add,ihx hxH,ihy hyH]
  apply LinearMap.ext
  intro q
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp q.property
  have hxH : x ∈ H := Submodule.mem_sup_left hx
  have hyH : y ∈ H := Submodule.mem_sup_right hy
  have hq : q = (⟨x,hxH⟩ : H) + ⟨y,hyH⟩ := by
    apply Subtype.ext
    exact hxy.symm
  rw [hq,map_add,map_add,hl x hx hxH,hr y hy hyH]


end VasiuICM
