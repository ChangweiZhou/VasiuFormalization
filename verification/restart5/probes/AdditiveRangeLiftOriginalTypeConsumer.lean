import RequestProject.Reuse.AdditiveRangeLift
noncomputable section
namespace VasiuICM
universe uL uP uX
variable {L : Type uL} {P : Type uP} {X : Type uX}
  [AddCommGroup L] [AddCommGroup P] [AddCommGroup X]
def additiveRangeLift_originalType (j : L →+ P) (hj : Function.Injective j)
    (f : X →+ P) (hf : ∀ x, f x ∈ j.range) : X →+ L := by
  exact additiveRangeLift j hj f hf

theorem additiveRangeLift_readback_originalType (j : L →+ P) (hj : Function.Injective j)
    (f : X →+ P) (hf : ∀ x, f x ∈ j.range) (x : X) :
    j (additiveRangeLift j hj f hf x) = f x := by
  exact additiveRangeLift_readback j hj f hf x

theorem additiveRangeLift_unique_originalType (j : L →+ P) (hj : Function.Injective j)
    (f : X →+ P) (hf : ∀ x, f x ∈ j.range) (g : X →+ L)
    (hg : ∀ x, j (g x) = f x) : g = additiveRangeLift j hj f hf := by
  exact additiveRangeLift_unique j hj f hf g hg
end VasiuICM
