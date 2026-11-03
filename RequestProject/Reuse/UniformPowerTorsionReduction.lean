import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Logic.Function.Iterate

noncomputable section
namespace VasiuICM
open scoped Pointwise
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Uniform r-power torsion and vanishing modulo r imply vanishing, without finite generation. -/
theorem uniformPowerTorsion_subsingleton_of_quotSMulTop (r : R) (n : ℕ)
    (hkill : ∀ m : M, r ^ n • m = 0) (hquot : Subsingleton (QuotSMulTop r M)) :
    Subsingleton M := by
  letI := hquot
  have hsurj : Function.Surjective (fun m : M => r • m) := by
    intro m
    have hm : m ∈ r • (⊤ : Submodule R M) :=
      (Submodule.Quotient.mk_eq_zero (r • (⊤ : Submodule R M))).mp
        (Subsingleton.elim (Submodule.Quotient.mk m) 0)
    obtain ⟨b, _, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists m r (⊤ : Submodule R M)).mp hm
    exact ⟨b, hb⟩
  have hz (m : M) : m = 0 := by
    obtain ⟨b, hb⟩ := hsurj.iterate n m
    rw [smul_iterate_apply] at hb
    exact hb.symm.trans (hkill b)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩
end VasiuICM
#print axioms VasiuICM.uniformPowerTorsion_subsingleton_of_quotSMulTop
