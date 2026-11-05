import RequestProject.Reuse.NormalTensorEnlargedOriginalReadbackSquares
import RequestProject.Reuse.WindowAdditiveSemilinearCokernelMap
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
  (F0 : P → P) (D0 : Q → P)

include hτ hi hδ in
def normalTensorEnlargedOriginalReadbackAdditiveMap :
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
      (∀ v : P, T (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A C h P 1 v) →
      (∀ q : Q, H (normalTensorEnlargedHodgeGenerator A B f J P Q q) = normalTensorEnlargedHodgeGenerator A C h K P Q q) →
      (∀ v : P, FB (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F0 v)) →
      (∀ v : P, FC (ringHomTensorTmul A C h P 1 v) = ringHomTensorTmul A C h P 1 (F0 v)) →
      (∀ q : Q, DB (normalTensorEnlargedHodgeGenerator A B f J P Q q) = ringHomTensorTmul A B f P 1 (D0 q)) →
      (∀ q : Q, DC (normalTensorEnlargedHodgeGenerator A C h K P Q q) = ringHomTensorTmul A C h P 1 (D0 q)) →
      (∀ (a : J) (v : (ringHomTensorCarrier A B f P)) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))), (q : (ringHomTensorCarrier A B f P)) = (a : B) • v → DB q = δB a • FB v) →
      (∀ (a : K) (v : (ringHomTensorCarrier A C h P)) (q : ↥((LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) : Submodule C (ringHomTensorCarrier A C h P))), (q : (ringHomTensorCarrier A C h P)) = (a : C) • v → DC q = δC a • FC v) →
      windowAdditiveCokernel (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) DB →+ windowAdditiveCokernel (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) DC := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  intro T H FB FC DB DC hH hTgen hHgen hFB hFC hDB hDC hAB hAC
  have hs := normalTensorEnlarged_original_readback_squares A B C f g h P Q J K τB τC hτ δB δC iMap hi hδ F0 D0 T H FB FC DB DC hH hTgen hHgen hFB hFC hDB hDC hAB hAC
  exact windowAdditiveSemilinearCokernelMap (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) DB (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) DC T H hH hs.2
include hτ hi hδ in
theorem normalTensorEnlargedOriginalReadbackAdditiveMap_mk :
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
      (hH : ∀ q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)), (H q : (ringHomTensorCarrier A C h P)) = T (q : (ringHomTensorCarrier A B f P))) →
      (hTgen : ∀ v : P, T (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A C h P 1 v) →
      (hHgen : ∀ q : Q, H (normalTensorEnlargedHodgeGenerator A B f J P Q q) = normalTensorEnlargedHodgeGenerator A C h K P Q q) →
      (hFB : ∀ v : P, FB (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F0 v)) →
      (hFC : ∀ v : P, FC (ringHomTensorTmul A C h P 1 v) = ringHomTensorTmul A C h P 1 (F0 v)) →
      (hDB : ∀ q : Q, DB (normalTensorEnlargedHodgeGenerator A B f J P Q q) = ringHomTensorTmul A B f P 1 (D0 q)) →
      (hDC : ∀ q : Q, DC (normalTensorEnlargedHodgeGenerator A C h K P Q q) = ringHomTensorTmul A C h P 1 (D0 q)) →
      (hAB : ∀ (a : J) (v : (ringHomTensorCarrier A B f P)) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))), (q : (ringHomTensorCarrier A B f P)) = (a : B) • v → DB q = δB a • FB v) →
      (hAC : ∀ (a : K) (v : (ringHomTensorCarrier A C h P)) (q : ↥((LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) : Submodule C (ringHomTensorCarrier A C h P))), (q : (ringHomTensorCarrier A C h P)) = (a : C) • v → DC q = δC a • FC v) →
      ∀ x : ringHomTensorCarrier A B f P,
      normalTensorEnlargedOriginalReadbackAdditiveMap A B C f g h P Q J K τB τC hτ δB δC iMap hi hδ F0 D0 T H FB FC DB DC hH hTgen hHgen hFB hFC hDB hDC hAB hAC (QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) DB).range x) =
      QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) DC).range (T x) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  intro T H FB FC DB DC hH hTgen hHgen hFB hFC hDB hDC hAB hAC x
  rfl

end VasiuICM
