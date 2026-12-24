import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

/-! A projective right endpoint splits the exact row;
flatness of the middle follows from native flat direct sums. In the actual
application the right endpoint has a produced Fin n basis. -/
noncomputable section
universe u
namespace VasiuICM
variable {R L M P : Type u} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P]

theorem flat_prod_of_flat [Module.Flat R L] [Module.Flat R P] :
    Module.Flat R (L × P) := by
  classical
  let T : Fin 2 → Type u := ![L,P]
  letI : ∀ i, AddCommGroup (T i) := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i <;>
      dsimp [T] <;> infer_instance
  letI : ∀ i, Module R (T i) := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i <;>
      dsimp [T] <;> infer_instance
  letI : ∀ i, Module.Flat R (T i) := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i <;>
      dsimp [T] <;> infer_instance
  let e : (L × P) ≃ₗ[R] (Π₀ i : Fin 2, T i) :=
    (LinearEquiv.piFinTwo R T).symm.trans
      (DFinsupp.linearEquivFunOnFintype (R := R)).symm
  exact Module.Flat.of_linearEquiv e

theorem flat_of_shortExact_projective_right
    (f : L →ₗ[R] M) (g : M →ₗ[R] P)
    (hf : Function.Injective f) (hex : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Flat R L] [Module.Projective R P] : Module.Flat R M := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property g (LinearMap.id : P →ₗ[R] P) hg
  let e : M ≃ₗ[R] L × P := (hex.splitSurjectiveEquiv hf ⟨s,hs⟩).val
  letI : Module.Flat R (L × P) := flat_prod_of_flat
  exact Module.Flat.of_linearEquiv e

end VasiuICM
#print axioms VasiuICM.flat_prod_of_flat
#print axioms VasiuICM.flat_of_shortExact_projective_right
