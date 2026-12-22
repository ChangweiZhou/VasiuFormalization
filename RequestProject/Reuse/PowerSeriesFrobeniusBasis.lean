import RequestProject.Reuse.PowerSeriesFrobeniusDecomposition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.CharP.Algebra

noncomputable section
namespace VasiuICM
open MvPowerSeries Module
variable (d p : ℕ) (hp : 0 < p) (k : Type*) [CommRing k] [ExpChar k p] [PerfectRing k p]

local instance powerSeries_expChar : ExpChar (MvPowerSeries (Fin d) k) p :=
  expChar_of_injective_ringHom (f := (MvPowerSeries.C : k →+* MvPowerSeries (Fin d) k))
    (by intro a b h; simpa using! congrArg MvPowerSeries.constantCoeff h) p

/-- The existing restriction-of-scalars module for the literal Frobenius ring map. -/
def powerSeriesFrobeniusModule :
    Module (MvPowerSeries (Fin d) k) (MvPowerSeries (Fin d) k) :=
  Module.compHom (MvPowerSeries (Fin d) k) (frobenius (MvPowerSeries (Fin d) k) p)

theorem powerSeriesFrobenius_smul :
    letI := powerSeriesFrobeniusModule d p k
    ∀ a b : MvPowerSeries (Fin d) k,
      @SMul.smul _ _ (powerSeriesFrobeniusModule d p k).toSMul a b = a ^ p * b := by
  intro a b
  rfl

include hp in
theorem powerSeriesFrobenius_linearIndependent :
    letI := powerSeriesFrobeniusModule d p k
    LinearIndependent (MvPowerSeries (Fin d) k)
      (fun r : Fin d → Fin p => monomial (residueExponent d p r) (1 : k)) := by
  classical
  letI := powerSeriesFrobeniusModule d p k
  apply Fintype.linearIndependent_iffₛ.mpr
  intro v w h r
  change (∑ s, (v s) ^ p * monomial (residueExponent d p s) (1 : k)) =
    ∑ s, (w s) ^ p * monomial (residueExponent d p s) (1 : k) at h
  have hvw : powerSeriesFrobeniusRecombine d p k v = powerSeriesFrobeniusRecombine d p k w := by
    simpa only [powerSeriesFrobeniusRecombine, mul_comm] using! h
  exact congrFun (powerSeriesFrobeniusRecombine_injective d p hp k hvw) r

include hp in
theorem powerSeriesFrobenius_spanning :
    letI := powerSeriesFrobeniusModule d p k
    ⊤ ≤ Submodule.span (MvPowerSeries (Fin d) k)
      (Set.range fun r : Fin d → Fin p => monomial (residueExponent d p r) (1 : k)) := by
  classical
  letI := powerSeriesFrobeniusModule d p k
  intro f _
  obtain ⟨v, hv, _⟩ := powerSeriesFrobenius_existsUnique d p hp k f
  have he : f = ∑ r, @SMul.smul _ _ (powerSeriesFrobeniusModule d p k).toSMul
      (v r) (monomial (residueExponent d p r) (1 : k)) := by
    change f = ∑ r, (v r) ^ p * monomial (residueExponent d p r) (1 : k)
    simpa only [powerSeriesFrobeniusRecombine, mul_comm] using! hv.symm
  rw [he]
  apply Submodule.sum_mem
  intro r _
  exact Submodule.smul_mem _ (v r) (Submodule.subset_span (Set.mem_range_self r))

def powerSeriesFrobeniusBasis :
    letI := powerSeriesFrobeniusModule d p k
    Basis (Fin d → Fin p) (MvPowerSeries (Fin d) k) (MvPowerSeries (Fin d) k) := by
  letI := powerSeriesFrobeniusModule d p k
  exact Basis.mk (powerSeriesFrobenius_linearIndependent d p hp k)
    (powerSeriesFrobenius_spanning d p hp k)

theorem powerSeriesFrobeniusBasis_apply (r : Fin d → Fin p) :
    powerSeriesFrobeniusBasis d p hp k r = monomial (residueExponent d p r) (1 : k) := by
  letI := powerSeriesFrobeniusModule d p k
  exact Basis.mk_apply (powerSeriesFrobenius_linearIndependent d p hp k)
    (powerSeriesFrobenius_spanning d p hp k) r

include hp in
theorem powerSeriesFrobenius_finiteFree :
    letI := powerSeriesFrobeniusModule d p k
    Module.Free (MvPowerSeries (Fin d) k) (MvPowerSeries (Fin d) k) ∧
    Module.Finite (MvPowerSeries (Fin d) k) (MvPowerSeries (Fin d) k) := by
  letI := powerSeriesFrobeniusModule d p k
  exact ⟨Module.Free.of_basis (powerSeriesFrobeniusBasis d p hp k),
    Module.Finite.of_basis (powerSeriesFrobeniusBasis d p hp k)⟩
end VasiuICM
#print axioms VasiuICM.powerSeriesFrobenius_smul
#print axioms VasiuICM.powerSeriesFrobenius_linearIndependent
#print axioms VasiuICM.powerSeriesFrobenius_spanning
#print axioms VasiuICM.powerSeriesFrobeniusBasis
#print axioms VasiuICM.powerSeriesFrobeniusBasis_apply
#print axioms VasiuICM.powerSeriesFrobenius_finiteFree
