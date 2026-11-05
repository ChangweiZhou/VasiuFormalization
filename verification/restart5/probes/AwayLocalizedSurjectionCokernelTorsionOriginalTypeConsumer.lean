import RequestProject.Reuse.AwayLocalizedSurjectionCokernelTorsion
noncomputable section
namespace VasiuICM

example :
    ∀ (A : Type*) [CommRing A] (M : Type*) (N : Type*)
      [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      [Module.Finite A N] (t : A) (g : M →ₗ[A] N),
    let U := Submonoid.powers t
    Function.Surjective (IsLocalizedModule.map U
      (LocalizedModule.mkLinearMap U M) (LocalizedModule.mkLinearMap U N) g) →
    ∃ n : ℕ, Module.IsTorsionBy A (N ⧸ LinearMap.range g) (t ^ n) :=
  awayLocalizedSurjection_exists_cokernelPowerTorsion
end VasiuICM
