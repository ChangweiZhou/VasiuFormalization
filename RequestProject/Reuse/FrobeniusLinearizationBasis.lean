import RequestProject.Reuse.ScalarExtensionLinearizationRange
import RequestProject.Reuse.ScalarExtensionBasisComparison
import Mathlib.RingTheory.FiniteType

noncomputable section
namespace VasiuICM
variable (S : Type*) [CommRing S] (σ : S →+* S)
  (P : Type*) [AddCommGroup P] [Module S P] {ι : Type*} (b : Module.Basis ι S P)

def ringHomTensorBasisEquiv :
    letI := ringHomTensorAddCommGroup S S σ P
    letI := ringHomTensorTargetModule S S σ P
    ringHomTensorCarrier S S σ P ≃ₗ[S] P :=
  ringHomTensorBasesEquiv S S σ P P b b

theorem ringHomTensorBasisEquiv_basis (i : ι) :
    ringHomTensorBasisEquiv S σ P b (ringHomTensorTmul S S σ P 1 (b i)) = b i :=
  ringHomTensorBasesEquiv_basis S S σ P P b b i

include b in

theorem ringHomTensorLinearization_bijective_of_span [Finite ι]
    (Ψ : P →ₛₗ[σ] P) (hΨ : Submodule.span S (Set.range Ψ) = ⊤) :
    Function.Bijective (ringHomTensorLinearization S S σ P P Ψ) := by
  letI := ringHomTensorAddCommGroup S S σ P
  letI := ringHomTensorTargetModule S S σ P
  letI : Module.Finite S P := Module.Finite.of_basis b
  have hs := (ringHomTensorLinearization_surjective_iff S S σ P P Ψ).mpr hΨ
  exact ⟨OrzechProperty.injective_of_surjective_of_injective
    (ringHomTensorBasisEquiv S σ P b).toLinearMap
    (ringHomTensorLinearization S S σ P P Ψ)
    (ringHomTensorBasisEquiv S σ P b).injective hs, hs⟩

def ringHomTensorLinearizationEquiv [Finite ι]
    (Ψ : P →ₛₗ[σ] P) (hΨ : Submodule.span S (Set.range Ψ) = ⊤) :
    letI := ringHomTensorAddCommGroup S S σ P
    letI := ringHomTensorTargetModule S S σ P
    ringHomTensorCarrier S S σ P ≃ₗ[S] P := by
  letI := ringHomTensorAddCommGroup S S σ P
  letI := ringHomTensorTargetModule S S σ P
  exact LinearEquiv.ofBijective (ringHomTensorLinearization S S σ P P Ψ)
    (ringHomTensorLinearization_bijective_of_span S σ P b Ψ hΨ)

theorem ringHomTensorLinearizationEquiv_tmul [Finite ι]
    (Ψ : P →ₛₗ[σ] P) (hΨ : Submodule.span S (Set.range Ψ) = ⊤) (s : S) (z : P) :
    ringHomTensorLinearizationEquiv S σ P b Ψ hΨ (ringHomTensorTmul S S σ P s z) = s • Ψ z := rfl

end VasiuICM
