import RequestProject.Reuse.IdealNormalCoordinatePreimage

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  (MB NB : Type*) [AddCommGroup MB] [Module B MB] [AddCommGroup NB] [Module B NB]

theorem exists_linear_lift_of_basis {ι : Type*} (b : Module.Basis ι A M)
    (r : M →ₛₗ[f] MB) (s : N →ₛₗ[f] NB) (hs : Function.Surjective s)
    (g : MB →ₗ[B] NB) : ∃ h : M →ₗ[A] N, s.comp h = g.comp r := by
  choose u hu using fun i => hs (g (r (b i)))
  refine ⟨b.constr A u, ?_⟩
  apply b.ext
  intro i
  change s ((b.constr A u) (b i)) = g (r (b i))
  rw [Module.Basis.constr_basis]
  exact hu i

end VasiuICM
