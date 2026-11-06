import RequestProject.Reuse.ProjectiveIdealImageTorsionKilling
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uP uM
variable (R : Type uR) [CommRing R]
  (P : Type uP) [AddCommGroup P] [Module R P] [Module.Projective R P]
  (M : Type uM) [AddCommGroup M] [Module R M]
def consume_projectiveIdealImage_kills_scalar_torsion (r : R) (I : Ideal R)
    (hI : ∀ a : R, r * a = 0 → ∀ i ∈ I, a * i = 0)
    (f : P →ₗ[R] M) (hf : LinearMap.range f ≤ I • (⊤ : Submodule R M))
    (x : P) (hx : r • x = 0) : f x = 0 := projectiveIdealImage_kills_scalar_torsion R P M r I hI f hf x hx
end VasiuICM
