import RequestProject.Vasiu.NatGradingIntExtension

noncomputable section
universe u v
namespace VasiuICM
variable {A : Type u} [Ring A]
variable {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]

/-- The literal extension-by-zero decomposition respects actual ring multiplication. -/
instance natGradingIntPiece_gradedMul : SetLike.GradedMul (natGradingIntPiece 𝒜) where
  mul_mem {i j} {a b} ha hb := by
    cases i with
    | ofNat i =>
        cases j with
        | ofNat j =>
            change a * b ∈ 𝒜 (i+j)
            exact SetLike.GradedMul.mul_mem ha hb
        | negSucc j =>
            have hb0 : b = 0 := hb
            subst b
            simpa only [mul_zero] using!
              (zero_mem (natGradingIntPiece 𝒜 ((i : ℤ) + Int.negSucc j)))
    | negSucc i =>
        have ha0 : a = 0 := ha
        subst a
        simpa only [zero_mul] using!
          (zero_mem (natGradingIntPiece 𝒜 (Int.negSucc i + j)))

end VasiuICM
#print axioms VasiuICM.natGradingIntPiece_gradedMul
