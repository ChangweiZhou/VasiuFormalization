import RequestProject.Reuse.NormalTensorEnlargedOperatorSquares
import RequestProject.Reuse.NormalOriginalSourceTensorHodgeSemilinearExt

noncomputable section
namespace VasiuICM
universe uA uB uP uN
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (J : Ideal B) (P : Type uP) [AddCommGroup P] [Module A P] (Q : Submodule A P)
  (N : Type uN) [AddCommGroup N] [Module B N] (τ : B →+* B)

/-- Generator uniqueness on the actual enlarged tensor Hodge submodule. -/
theorem normalTensorEnlargedDivided_ext :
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
    apply normalOriginalSourceTensorHodgeSemilinear_ext_generator A B f P N τ Q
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

/-- Native operator pairs are determined by original one-tensor readbacks and ideal action. -/
theorem normalTensorEnlargedOperators_unique :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (F1 F2 : ringHomTensorCarrier A B f P →ₛₗ[τ] ringHomTensorCarrier A B f P)
      (D1 D2 : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₛₗ[τ] ringHomTensorCarrier A B f P)
      (δ : J →ₛₗ[τ] B),
      (∀ v : P, F1 (ringHomTensorTmul A B f P 1 v) = F2 (ringHomTensorTmul A B f P 1 v)) →
      (∀ q : Q, D1 (normalTensorEnlargedHodgeGenerator A B f J P Q q) =
        D2 (normalTensorEnlargedHodgeGenerator A B f J P Q q)) →
      (∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))),
        (q : ringHomTensorCarrier A B f P) = (a:B) • v → D1 q = δ a • F1 v) →
      (∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))),
        (q : ringHomTensorCarrier A B f P) = (a:B) • v → D2 q = δ a • F2 v) →
      F1 = F2 ∧ D1 = D2 := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro F1 F2 D1 D2 δ hF hD ha1 ha2
  have hfe : F1 = F2 :=
    ringHomTensorSemilinear_ext_tmul_one A B f P (ringHomTensorCarrier A B f P) τ F1 F2 hF
  refine ⟨hfe, ?_⟩
  apply normalTensorEnlargedDivided_ext A B f J P Q (ringHomTensorCarrier A B f P) τ D1 D2 hD
  intro a v q hq
  rw [ha1 a v q hq,ha2 a v q hq,hfe]

end VasiuICM
