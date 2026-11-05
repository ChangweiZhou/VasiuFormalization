import RequestProject.Reuse.AwayLocalizedInjectivityDescent
noncomputable section
namespace VasiuICM

example :
    ∀ (A : Type*) [CommRing A] (M : Type*) (N : Type*)
      [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      (t : A) (g : M →ₗ[A] N),
    IsSMulRegular M t →
    let U := Submonoid.powers t
    Function.Injective (IsLocalizedModule.map U
      (LocalizedModule.mkLinearMap U M) (LocalizedModule.mkLinearMap U N) g) →
    Function.Injective g :=
  awayLocalizedMap_injective_of_source_regular
end VasiuICM
