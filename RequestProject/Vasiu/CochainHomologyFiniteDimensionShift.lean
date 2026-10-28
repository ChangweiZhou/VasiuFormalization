import RequestProject.Vasiu.ModuleCatExactFiniteMiddle
import Mathlib.Algebra.Homology.HomologySequence

/-! The native connecting sequence gives the one-degree finiteness step
used by the finite partial-syzygy argument. No splitting is assumed. -/
noncomputable section
universe u v
open CategoryTheory
namespace VasiuICM
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem cochainHomology_finite_dimensionShift
    (S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ))
    (hS : S.ShortExact) (q : ℕ)
    [Module.Finite R (S.X₂.homology q)]
    [Module.Finite R (S.X₁.homology (q+1))] :
    Module.Finite R (S.X₃.homology q) :=
  moduleCat_exact_middle_finite _ (hS.homology_exact₃ q (q+1) rfl)

end VasiuICM
#print axioms VasiuICM.cochainHomology_finite_dimensionShift
