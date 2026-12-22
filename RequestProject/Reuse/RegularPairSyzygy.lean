import Mathlib.RingTheory.Regular.IsSMulRegular

noncomputable section
open scoped Pointwise
namespace VasiuICM

/-- The unique middle syzygy of a regular pair, without any extension premise. -/
theorem regularPair_syzygy_unique
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : R) (hx : IsSMulRegular M x) (hy : IsSMulRegular (QuotSMulTop x M) y)
    (a b : M) (h : x • a + y • b = 0) :
    ∃! c : M, a = -(y • c) ∧ b = x • c := by
  have hyb : y • b = -(x • a) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa only [add_comm] using! h
  have hb : b ∈ x • (⊤ : Submodule R M) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hy (by
      rw [hyb]
      exact Submodule.neg_mem _
        (Submodule.smul_mem_pointwise_smul a x ⊤ (Submodule.mem_top)))
  obtain ⟨c, _, hc⟩ := (Submodule.mem_smul_pointwise_iff_exists b x (⊤ : Submodule R M)).mp hb
  have hz : a + y • c = 0 := hx (by
    simpa only [smul_add, smul_comm x y c, hc, smul_zero] using! h)
  have ha : a = -(y • c) := by
    simpa only [add_sub_cancel_right, zero_sub] using! congrArg (fun z : M => z - y • c) hz
  refine ⟨c, ⟨ha, hc.symm⟩, ?_⟩
  intro d hd
  exact hx (hd.2.symm.trans hc.symm)
end VasiuICM
#print axioms VasiuICM.regularPair_syzygy_unique
