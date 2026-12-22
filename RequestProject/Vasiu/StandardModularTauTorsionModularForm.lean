import RequestProject.External.FLT.PeriodPairTorsionModularForm
import RequestProject.External.FLT.PeriodPairUniformizationDefinitions
import RequestProject.Vasiu.EisensteinTauLattice

/-!
# Torsion modular forms for Vasiu's ordered period pair

The copied FLT torsion theorem uses the ordered period pair `(tau, 1)`, while
`EisensteinTauLattice.tauPair` stores `(1, tau)`.  These pairs are not equal,
but they span the same integral lattice.  Consequently their Weierstrass
functions agree.

Vasiu's `latEquiv` deliberately swaps the stored basis coordinates: the vector
`(a0, a1)` represents `a0 * tau + a1`.  The theorem
`torsionArgument_eq_latEquiv_div` records that this is exactly the argument in
the FLT modular-form theorem.  The final endpoint therefore transfers the
weight-two modularity, slash action, and cusp limit to Vasiu's actual
`tauPair`, with no change of labels hidden in an assumption.
-/

namespace VasiuICM
namespace StandardModularTauTorsionModularForm

open EisensteinTauLattice
open scoped MatrixGroups ModularForm Topology Real Matrix

noncomputable section

/-- Vasiu's `(1, tau)` pair and FLT's `(tau, 1)` pair span the same integral
lattice. -/
theorem tauPair_lattice_eq_ofTau (τ : UpperHalfPlane) :
    (tauPair τ).lattice = (PeriodPair.ofTau τ).lattice := by
  change Submodule.span ℤ {(1 : ℂ), (τ : ℂ)} =
    Submodule.span ℤ {(τ : ℂ), (1 : ℂ)}
  rw [Set.pair_comm]

/-- The Weierstrass functions are insensitive to the swap of the two lattice
generators. -/
theorem ofTau_weierstrassP_eq_tauPair (τ : UpperHalfPlane) :
    (PeriodPair.ofTau τ).weierstrassP = (tauPair τ).weierstrassP := by
  funext z
  simp only [PeriodPair.weierstrassP]
  rw [← tauPair_lattice_eq_ofTau τ]

/-- The FLT torsion argument is exactly Vasiu's lattice coordinate, divided
by the level.  In particular `(1,0)` denotes `tau/N` and `(0,1)` denotes
`1/N` under `latEquiv`. -/
theorem torsionArgument_eq_latEquiv_div
    (τ : UpperHalfPlane) (N : ℕ) (a : Fin 2 → ZMod N) :
    ((((a 0).val : ℂ) * (τ : ℂ) + (a 1).val) / N) =
      (((EisensteinTauLattice.latEquiv τ
        (fun i => ((a i).val : ℤ)) : (tauPair τ).lattice) : ℂ) / N) := by
  rw [EisensteinTauLattice.latEquiv_coe]
  push_cast
  rfl

/-- Torsion `weierstrassP` values for Vasiu's actual `(1, tau)` period pair
are weight-two modular forms for the principal congruence subgroup, with the
explicit right action on torsion coordinates and the explicit cusp limit. -/
theorem weierstrassP_torsion_modularForm_slash_tendsto_atImInfty
    (N : ℕ) [NeZero N] (a : Fin 2 → ZMod N) :
    let W : (Fin 2 → ZMod N) → UpperHalfPlane → ℂ :=
      fun b τ => (tauPair τ).weierstrassP
        ((((b 0).val : ℂ) * (τ : ℂ) + (b 1).val) / N)
    (∃ F : ModularForm (CongruenceSubgroup.Gamma N) 2, ⇑F = W a) ∧
    (∀ γ : SL(2, ℤ), W a ∣[(2 : ℤ)] γ =
      W (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) ∧
    (a ≠ 0 → Filter.Tendsto (W a) UpperHalfPlane.atImInfty
      (nhds (-((Real.pi : ℂ) ^ 2 / 3) +
        if a 0 = 0 then
          (Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * (a 1).val / N) ^ 2
        else 0))) := by
  have h := PeriodPair.weierstrassP_torsion_modularForm_slash_tendsto_atImInfty
    (fun τ => PeriodPair.ofTau τ) (by intro τ; simp) N a
  simpa only [ofTau_weierstrassP_eq_tauPair] using! h

end


end StandardModularTauTorsionModularForm
end VasiuICM
