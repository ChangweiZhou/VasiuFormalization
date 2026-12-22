import RequestProject.Reuse.WittFrobeniusDecomposition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.CharP.Algebra

noncomputable section
namespace VasiuICM
open MvPowerSeries Module
variable (d p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin d) (WittVector p k)
local notation "σ" => wittPowerSeriesFrobenius d p k

/-- The existing restriction-of-scalars module for the literal Witt Frobenius/variable-expansion map. -/
def wittFrobeniusModule :
    Module (S) (S) :=
  Module.compHom (S) σ

theorem wittFrobenius_smul :
    letI := wittFrobeniusModule d p k
    ∀ a b : S,
      @SMul.smul _ _ (wittFrobeniusModule d p k).toSMul a b = σ a * b := by
  intro a b
  rfl

theorem wittFrobenius_linearIndependent :
    letI := wittFrobeniusModule d p k
    LinearIndependent (S)
      (fun r : Fin d → Fin p => monomial (residueExponent d p r) (1 : WittVector p k)) := by
  classical
  letI := wittFrobeniusModule d p k
  apply Fintype.linearIndependent_iffₛ.mpr
  intro v w h r
  change (∑ s, σ (v s) * monomial (residueExponent d p s) (1 : WittVector p k)) =
    ∑ s, σ (w s) * monomial (residueExponent d p s) (1 : WittVector p k) at h
  have hvw : wittFrobeniusRecombine d p k v = wittFrobeniusRecombine d p k w := by
    simpa only [wittFrobeniusRecombine, mul_comm] using! h
  exact congrFun (wittFrobeniusRecombine_injective d p k hvw) r

theorem wittFrobenius_spanning :
    letI := wittFrobeniusModule d p k
    ⊤ ≤ Submodule.span (S)
      (Set.range fun r : Fin d → Fin p => monomial (residueExponent d p r) (1 : WittVector p k)) := by
  classical
  letI := wittFrobeniusModule d p k
  intro f _
  obtain ⟨v, hv, _⟩ := wittFrobenius_existsUnique d p k f
  have he : f = ∑ r, @SMul.smul _ _ (wittFrobeniusModule d p k).toSMul
      (v r) (monomial (residueExponent d p r) (1 : WittVector p k)) := by
    change f = ∑ r, σ (v r) * monomial (residueExponent d p r) (1 : WittVector p k)
    simpa only [wittFrobeniusRecombine, mul_comm] using! hv.symm
  rw [he]
  apply Submodule.sum_mem
  intro r _
  exact Submodule.smul_mem _ (v r) (Submodule.subset_span (Set.mem_range_self r))

def wittFrobeniusBasis :
    letI := wittFrobeniusModule d p k
    Basis (Fin d → Fin p) (S) (S) := by
  letI := wittFrobeniusModule d p k
  exact Basis.mk (wittFrobenius_linearIndependent d p k)
    (wittFrobenius_spanning d p k)

theorem wittFrobeniusBasis_apply (r : Fin d → Fin p) :
    wittFrobeniusBasis d p k r = monomial (residueExponent d p r) (1 : WittVector p k) := by
  letI := wittFrobeniusModule d p k
  exact Basis.mk_apply (wittFrobenius_linearIndependent d p k)
    (wittFrobenius_spanning d p k) r

theorem wittFrobenius_finiteFree :
    letI := wittFrobeniusModule d p k
    Module.Free (S) (S) ∧
    Module.Finite (S) (S) := by
  letI := wittFrobeniusModule d p k
  exact ⟨Module.Free.of_basis (wittFrobeniusBasis d p k),
    Module.Finite.of_basis (wittFrobeniusBasis d p k)⟩
end VasiuICM
#print axioms VasiuICM.wittFrobenius_smul
#print axioms VasiuICM.wittFrobenius_linearIndependent
#print axioms VasiuICM.wittFrobenius_spanning
#print axioms VasiuICM.wittFrobeniusBasis
#print axioms VasiuICM.wittFrobeniusBasis_apply
#print axioms VasiuICM.wittFrobenius_finiteFree
