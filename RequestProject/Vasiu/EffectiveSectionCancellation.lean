import Mathlib.Algebra.Module.LinearMap.Defs

/-! Cancellation derived from the injectivity of multiplication by the
actual effective section and a genuine target frame. No regularity under
restriction is assumed. -/
noncomputable section
namespace VasiuICM
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]

theorem smul_injective_of_effective_frame (q : N) (r : R)
    (hq : Function.Surjective (fun a : R => a • q))
    (hinj : Function.Injective (fun a : R => a • (r • q))) :
    Function.Injective (fun x : N => r • x) := by
  intro x y h
  obtain ⟨a,rfl⟩ := hq x
  obtain ⟨b,rfl⟩ := hq y
  have hab : a = b := hinj ((smul_comm a r q).trans (h.trans (smul_comm r b q)))
  rw [hab]

theorem linearMap_eq_of_effective_frame
    (f g : M →ₗ[R] N) (p : M) (q : N) (r : R)
    (hp : Function.Surjective (fun a : R => a • p))
    (hq : Function.Surjective (fun a : R => a • q))
    (hinj : Function.Injective (fun a : R => a • (r • q)))
    (hfg : f (r • p) = g (r • p)) : f = g := by
  ext x
  obtain ⟨a,rfl⟩ := hp x
  apply smul_injective_of_effective_frame q r hq hinj
  calc
    r • f (a • p) = a • f (r • p) := by
      rw [map_smul, map_smul, smul_comm]
    _ = a • g (r • p) := congrArg (fun z : N => a • z) hfg
    _ = r • g (a • p) := by
      rw [map_smul, map_smul, smul_comm]

end VasiuICM
#print axioms VasiuICM.smul_injective_of_effective_frame
#print axioms VasiuICM.linearMap_eq_of_effective_frame
