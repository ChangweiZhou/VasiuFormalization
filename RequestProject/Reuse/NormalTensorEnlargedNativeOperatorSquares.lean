import RequestProject.Reuse.NormalTensorEnlargedSemilinearTargetExt
noncomputable section
namespace VasiuICM
universe uA uB uC uP
variable (A : Type uA) (B : Type uB) (C : Type uC) [CommRing A] [CommRing B] [CommRing C]
  (f : A →+* B) (g : B →+* C) (h : A →+* C)
  (P : Type uP) [AddCommGroup P] [Module A P] (Q : Submodule A P)
  (J : Ideal B) (K : Ideal C) (τB : B →+* B) (τC : C →+* C)
  (hτ : ∀ b, g (τB b) = τC (g b))
  (δB : J →ₛₗ[τB] B) (δC : K →ₛₗ[τC] C)
  (iMap : J → K) (hi : ∀ a : J, (iMap a : C) = g (a : B))
  (hδ : ∀ a : J, g (δB a) = δC (iMap a))

include hτ hi hδ in
theorem normalTensorEnlarged_native_operator_squares :
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
    ∀ (T : (ringHomTensorCarrier A B f P) →ₛₗ[g] (ringHomTensorCarrier A C h P)) (H : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₛₗ[g] ↥((LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) : Submodule C (ringHomTensorCarrier A C h P)))
      (FB : (ringHomTensorCarrier A B f P) →ₛₗ[τB] (ringHomTensorCarrier A B f P)) (FC : (ringHomTensorCarrier A C h P) →ₛₗ[τC] (ringHomTensorCarrier A C h P))
      (DB : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₛₗ[τB] (ringHomTensorCarrier A B f P)) (DC : ↥((LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) : Submodule C (ringHomTensorCarrier A C h P)) →ₛₗ[τC] (ringHomTensorCarrier A C h P)),
      (∀ q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)), (H q : (ringHomTensorCarrier A C h P)) = T (q : (ringHomTensorCarrier A B f P))) →
      (∀ v : P, T (FB (ringHomTensorTmul A B f P 1 v)) = FC (T (ringHomTensorTmul A B f P 1 v))) →
      (∀ q : Q, T (DB (normalTensorEnlargedHodgeGenerator A B f J P Q q)) = DC (H (normalTensorEnlargedHodgeGenerator A B f J P Q q))) →
      (∀ (a : J) (v : (ringHomTensorCarrier A B f P)) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))), (q : (ringHomTensorCarrier A B f P)) = (a : B) • v → DB q = δB a • FB v) →
      (∀ (a : K) (v : (ringHomTensorCarrier A C h P)) (q : ↥((LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) : Submodule C (ringHomTensorCarrier A C h P))), (q : (ringHomTensorCarrier A C h P)) = (a : C) • v → DC q = δC a • FC v) →
      (∀ v : (ringHomTensorCarrier A B f P), T (FB v) = FC (T v)) ∧ (∀ q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)), T (DB q) = DC (H q)) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  intro T H FB FC DB DC hH hFgen hDgen hAB hAC
  letI : RingHomCompTriple τB g (g.comp τB) := ⟨rfl⟩
  letI : RingHomCompTriple g τC (g.comp τB) := ⟨by ext b; exact (hτ b).symm⟩
  have hF : T.comp FB = FC.comp T := by
    apply ringHomTensorSemilinearTarget_ext_tmul_one A B f P C (ringHomTensorCarrier A C h P) (g.comp τB)
    exact hFgen
  have hD : T.comp DB = DC.comp H := by
    apply normalTensorEnlargedDivided_target_ext A B f J P Q C (ringHomTensorCarrier A C h P) (g.comp τB)
    · exact hDgen
    · intro a v q hq
      change T (DB q) = DC (H q)
      rw [hAB a v q hq, LinearMap.map_smulₛₗ]
      have hqC : (H q : (ringHomTensorCarrier A C h P)) = (iMap a : C) • T v := by
        rw [hH q, hq, LinearMap.map_smulₛₗ, hi]
      rw [hAC (iMap a) (T v) (H q) hqC, hδ]
      have hv : T (FB v) = FC (T v) := LinearMap.congr_fun hF v
      rw [hv]
  exact ⟨fun v => LinearMap.congr_fun hF v, fun q => LinearMap.congr_fun hD q⟩
end VasiuICM
