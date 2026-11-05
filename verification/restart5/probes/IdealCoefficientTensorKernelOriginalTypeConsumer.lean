import RequestProject.Reuse.IdealCoefficientTensorKernel
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uT uL uN uP
variable (R : Type uR) [CommRing R] (S : Type uS) [CommRing S]
  (T : Type uT) [CommRing T] (f : R →+* S) (g : S →+* T)
  (l : Type uL) (n : Type uN) [Fintype l] [Fintype n]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (n → R)) ≃ₗ[R] P)

def consume_coefficientReductionLinear :
    letI := Module.compHom S f;
    letI := Module.compHom T (g.comp f);
    S →ₗ[R] T := by
  exact coefficientReductionLinear R S T f g

def consume_coefficientReductionTensor :
    letI := Module.compHom S f;
    letI := Module.compHom T (g.comp f);
    S ⊗[R] P →ₗ[R] T ⊗[R] P := by
  exact coefficientReductionTensor R S T f g P

theorem consume_coefficientReductionTensor_tmul (s : S) (x : P) :
    letI := Module.compHom S f;
    letI := Module.compHom T (g.comp f);
    coefficientReductionTensor R S T f g P (s ⊗ₜ[R] x) = g s ⊗ₜ[R] x := by
  exact coefficientReductionTensor_tmul R S T f g P s x

theorem consume_coefficientReductionTensor_coordinates :
    letI := Module.compHom S f;
    letI := Module.compHom T (g.comp f);
    ∀ x : S ⊗[R] P,
    normalCoefficientTensorEquiv R T l n P e (coefficientReductionTensor R S T f g P x) =
      (fun a => g ((normalCoefficientTensorEquiv R S l n P e x).1 a),
       fun b => g ((normalCoefficientTensorEquiv R S l n P e x).2 b)) := by
  exact coefficientReductionTensor_coordinates R S T f g l n P e

include e in
theorem consume_idealCoefficientTensorInclusion_range_kernel :
    letI := Module.compHom S f;
    letI := Module.compHom T (g.comp f);
    letI := Module.compHom (RingHom.ker g) f;
    LinearMap.range (idealCoefficientTensorInclusion R P S f (RingHom.ker g)) =
      LinearMap.ker (coefficientReductionTensor R S T f g P) := by
  exact idealCoefficientTensorInclusion_range_kernel R S T f g l n P e

end VasiuICM
