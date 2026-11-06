import RequestProject.Reuse.ProjectiveScalarDivisibilityLift
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uP uM
variable (R : Type uR) [CommRing R]
  (P : Type uP) [AddCommGroup P] [Module R P] [Module.Projective R P]
  (M : Type uM) [AddCommGroup M] [Module R M]
def consume_projectiveScalarDivisibilityLift_exists (r : R) (g : P →ₗ[R] M)
    (hg : LinearMap.range g ≤ (Ideal.span {r} : Ideal R) • (⊤ : Submodule R M)) :
    ∃ h : P →ₗ[R] M, (r • (LinearMap.id : M →ₗ[R] M)).comp h = g := projectiveScalarDivisibilityLift_exists R P M r g hg
end VasiuICM
