import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

/-! Trusted pinned-only completion descent input. We do not need to prove the
completion is a local ring: its actual residue evaluation already witnesses
that the extended maximal ideal is proper. No Noetherian or completion-flatness
theorem is imported or assumed covertly; flatness is an explicit input. -/
noncomputable section
namespace VasiuICM
open IsLocalRing
variable (H : Type*) [CommRing H] [IsLocalRing H]

/-- The actual completed maximal ideal is killed by the actual residue map. -/
theorem localCompletion_maximalIdeal_smul_le_evalOne_ker :
    maximalIdeal H • (⊤ : Submodule H (AdicCompletion (maximalIdeal H) H)) ≤
      LinearMap.ker (AdicCompletion.evalOneₐ (maximalIdeal H)).toLinearMap := by
  apply Submodule.smul_le.mpr
  intro r hr x _
  change AdicCompletion.evalOneₐ (maximalIdeal H) (r • x) = 0
  rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]

/-- A concrete nonzero residue quotient witnesses properness; no new localness
instance on the completion is required. -/
theorem localCompletion_maximalIdeal_smul_ne_top :
    maximalIdeal H • (⊤ : Submodule H (AdicCompletion (maximalIdeal H) H)) ≠ ⊤ := by
  letI : Field (H ⧸ maximalIdeal H) := Ideal.Quotient.field (maximalIdeal H)
  intro heq
  have hone : (1 : AdicCompletion (maximalIdeal H) H) ∈
      maximalIdeal H • (⊤ : Submodule H (AdicCompletion (maximalIdeal H) H)) := by
    rw [heq]
    trivial
  have hz := localCompletion_maximalIdeal_smul_le_evalOne_ker H hone
  change AdicCompletion.evalOneₐ (maximalIdeal H) 1 = 0 at hz
  exact one_ne_zero (by simpa only [map_one] using! hz)

/-- Flat completion over a local ring is faithfully flat, proved from the
original maximal-ideal-adic inverse limit and its residue evaluation. -/
theorem localCompletion_faithfullyFlat_of_flat
    [Module.Flat H (AdicCompletion (maximalIdeal H) H)] :
    Module.FaithfullyFlat H (AdicCompletion (maximalIdeal H) H) where
  toFlat := inferInstance
  submodule_ne_top := by
    intro m hm
    rw [IsLocalRing.eq_maximalIdeal hm]
    exact localCompletion_maximalIdeal_smul_ne_top H

#print axioms localCompletion_maximalIdeal_smul_ne_top
#print axioms localCompletion_faithfullyFlat_of_flat
end VasiuICM
