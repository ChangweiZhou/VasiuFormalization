import RequestProject.Reuse.WittFiniteTargetResidueHom
import RequestProject.Reuse.WittFullToFiniteRestrictedSurjective
import Mathlib.RingTheory.LocalRing.Basic

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n)

/-- The intrinsic finite restricted Witt target is local: its residue map supplies
nontriviality, and the already produced full restricted target surjects onto it. -/
theorem wittFiniteTarget_isLocalRing :
    IsLocalRing (wittFiniteTargetRestrictedSubring p k n hn) := by
  letI : Nontrivial (wittFiniteTargetRestrictedSubring p k n hn) :=
    (wittFiniteTargetResidueHom p k n hn).domain_nontrivial
  letI : IsLocalRing (wittFinTwoRestrictedSubring p k) :=
    wittRestricted_isLocalRing p k
  exact IsLocalRing.of_surjective' (wittFullToFiniteRestrictedMap p k n hn)
    (wittFullToFiniteRestrictedMap_surjective p k n hn)
end VasiuICM
