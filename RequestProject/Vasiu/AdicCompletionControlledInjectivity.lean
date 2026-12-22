import RequestProject.Vasiu.ProjectiveAdicFinitePiFiltration
import Mathlib.RingTheory.AdicCompletion.Exactness

/-! The native completion injectivity argument with its genuine filtration
input exposed. No finite module hypothesis is used: a uniform inverse-image
bound replaces the Artin--Rees invocation in the native proof. -/
noncomputable section
universe u
open LinearMap
namespace VasiuICM
variable {R : Type u} [CommRing R] (I : Ideal R)
variable {M V : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]

theorem adicCompletion_map_injective_of_uniform_strict
    (f : M →ₗ[R] V) (k : ℕ)
    (hstrict : ∀ n x, f x ∈ I ^ (k+n) • (⊤ : Submodule R V) →
      x ∈ I ^ n • (⊤ : Submodule R M)) :
    Function.Injective (AdicCompletion.map I f) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x
  apply AdicCompletion.induction_on I M x (fun a => ?_)
  intro hx
  refine AdicCompletion.mk_zero_of I M a ⟨0,fun n _ =>
    ⟨k+n,Nat.le_add_left n k,n,le_rfl,?_⟩⟩
  apply hstrict n
  simpa using! congrArg (fun z => z.val (k+n)) hx

end VasiuICM
#print axioms VasiuICM.adicCompletion_map_injective_of_uniform_strict
