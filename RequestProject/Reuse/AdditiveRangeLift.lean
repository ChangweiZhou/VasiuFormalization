import Mathlib.Algebra.Group.Subgroup.Ker
noncomputable section
namespace VasiuICM
universe uL uP uX
variable {L : Type uL} {P : Type uP} {X : Type uX}
  [AddCommGroup L] [AddCommGroup P] [AddCommGroup X]
/-- An actual additive lift through an injective realization, using its range. -/
def additiveRangeLift (j : L →+ P) (hj : Function.Injective j)
    (f : X →+ P) (hf : ∀ x, f x ∈ j.range) : X →+ L :=
  (AddMonoidHom.ofInjective hj).symm.toAddMonoidHom.comp (f.codRestrict j.range hf)
/-- The lift retains the original ambient map. -/
theorem additiveRangeLift_readback (j : L →+ P) (hj : Function.Injective j)
    (f : X →+ P) (hf : ∀ x, f x ∈ j.range) (x : X) :
    j (additiveRangeLift j hj f hf x) = f x := by
  exact AddMonoidHom.apply_ofInjective_symm hj ⟨f x, hf x⟩
/-- Injectivity makes the additive lift unique. -/
theorem additiveRangeLift_unique (j : L →+ P) (hj : Function.Injective j)
    (f : X →+ P) (hf : ∀ x, f x ∈ j.range) (g : X →+ L)
    (hg : ∀ x, j (g x) = f x) : g = additiveRangeLift j hj f hf := by
  ext x
  apply hj
  exact (hg x).trans (additiveRangeLift_readback j hj f hf x).symm
end VasiuICM
