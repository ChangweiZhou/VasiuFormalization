import RequestProject.Reuse.ProjectiveIdealCoefficientTensorInclusion
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (P : Type uP) [AddCommGroup P] [Module R P] [Module.Projective R P]
  (f : R →+* S) (K : Ideal S)
theorem consume_projectiveIdealCoefficientTensorInclusion_injective :
    letI := Module.compHom S f
    letI := Module.compHom K f
    Function.Injective (idealCoefficientTensorInclusion R P S f K) := projectiveIdealCoefficientTensorInclusion_injective R S P f K
end VasiuICM
