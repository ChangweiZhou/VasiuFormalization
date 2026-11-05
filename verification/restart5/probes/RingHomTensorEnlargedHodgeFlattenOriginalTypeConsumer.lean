import RequestProject.Reuse.RingHomTensorEnlargedHodgeFlatten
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

example :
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
  exact ringHomTensorFlatten_normalCoordinates R S T i j l n P e

variable (I : Ideal R) (J : Ideal S) (K : Ideal T) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l n))
  (hIJ : I ≤ Ideal.comap i J) (hJK : J ≤ Ideal.comap j K)

include hQ hIJ hJK in
example :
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
  exact ringHomTensorFlatten_enlargedHodge_mem_iff R S T i j l n P e I J K Q hQ hIJ hJK
end VasiuICM
