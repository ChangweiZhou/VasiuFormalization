import RequestProject.Reuse.RegularPairSyzygy

noncomputable section
open scoped Pointwise
namespace VasiuICM

/-- The second regular element remains regular modulo every power of the first. -/
theorem regularPair_pow_first
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : R) (hx : IsSMulRegular M x) (hy : IsSMulRegular (QuotSMulTop x M) y)
    (m : ℕ) : IsSMulRegular (QuotSMulTop (x ^ m) M) y := by
  induction m with
  | zero =>
      apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2
      intro a _
      simp
  | succ m ih =>
      apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2
      intro a ha
      obtain ⟨b, _, hb⟩ :=
        (Submodule.mem_smul_pointwise_iff_exists (y • a) (x ^ (m + 1)) (⊤ : Submodule R M)).mp ha
      have hya : y • a = x • ((x ^ m) • b) := by
        simpa only [pow_succ', mul_smul] using! hb.symm
      have ha1 : a ∈ x • (⊤ : Submodule R M) :=
        mem_of_isSMulRegular_quotient_of_smul_mem hy (by
          rw [hya]
          exact Submodule.smul_mem_pointwise_smul _ x ⊤ (Submodule.mem_top))
      obtain ⟨c, _, hc⟩ :=
        (Submodule.mem_smul_pointwise_iff_exists a x (⊤ : Submodule R M)).mp ha1
      have hyc : y • c = (x ^ m) • b := hx (by
        calc
          x • (y • c) = y • (x • c) := smul_comm x y c
          _ = y • a := congrArg (fun z : M => y • z) hc
          _ = x • ((x ^ m) • b) := hya)
      have hc1 : c ∈ (x ^ m) • (⊤ : Submodule R M) :=
        mem_of_isSMulRegular_quotient_of_smul_mem ih (by
          rw [hyc]
          exact Submodule.smul_mem_pointwise_smul b (x ^ m) ⊤ (Submodule.mem_top))
      obtain ⟨d, _, hd⟩ :=
        (Submodule.mem_smul_pointwise_iff_exists c (x ^ m) (⊤ : Submodule R M)).mp hc1
      apply (Submodule.mem_smul_pointwise_iff_exists a (x ^ (m + 1)) (⊤ : Submodule R M)).2
      refine ⟨d, Submodule.mem_top, ?_⟩
      simpa only [pow_succ', mul_smul, hd] using! hc

/-- Finite saturation under every power of the second regular element. -/
theorem regularPair_powered_saturation
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : R) (hx : IsSMulRegular M x) (hy : IsSMulRegular (QuotSMulTop x M) y)
    (m n : ℕ) (a : M) (h : (y ^ n) • a ∈ (x ^ m) • (⊤ : Submodule R M)) :
    a ∈ (x ^ m) • (⊤ : Submodule R M) :=
  mem_of_isSMulRegular_quotient_of_smul_mem
    ((regularPair_pow_first x y hx hy m).pow n) h

end VasiuICM
#print axioms VasiuICM.regularPair_pow_first
#print axioms VasiuICM.regularPair_powered_saturation
