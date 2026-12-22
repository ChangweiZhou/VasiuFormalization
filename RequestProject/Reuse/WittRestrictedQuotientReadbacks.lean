import RequestProject.Reuse.WittRestrictedDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "B" => wittFinTwoRestrictedSubring p k
local notation "I" => RingHom.ker (wittRestrictedConstantCoeff p k)

theorem wittRestrictedConstantCoeff_kappa (a : S) :
    wittRestrictedConstantCoeff p k (wittFinTwoRestrictedKappa p k a) =
      Ideal.Quotient.mk (Ideal.span {E}) a :=
  wittFinTwoFullWittKappa_coeff_zero p k a

theorem wittRestrictedConstantCoeff_surjective : Function.Surjective (wittRestrictedConstantCoeff p k) := by
  intro q
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨wittFinTwoRestrictedKappa p k a, wittRestrictedConstantCoeff_kappa p k a⟩

def wittRestrictedQuotientEquiv : B ⧸ I ≃+* Q :=
  (wittRestrictedConstantCoeff p k).quotientKerEquivOfSurjective
    (wittRestrictedConstantCoeff_surjective p k)

theorem wittRestrictedQuotientEquiv_mk (w : B) :
    wittRestrictedQuotientEquiv p k (Ideal.Quotient.mk I w) = wittRestrictedConstantCoeff p k w := rfl

def wittRestrictedVOne (hp : 3 ≤ p) : I :=
  ⟨wittFinTwoRestrictedVerschiebung p k hp 1, by
    change (WittVector.verschiebung (1 : WittVector p Q)).coeff 0 = 0
    exact WittVector.verschiebung_coeff_zero _⟩

theorem wittRestrictedDividedFrobenius_VOne (hp : 3 ≤ p) :
    wittRestrictedDividedFrobenius p k hp (wittRestrictedVOne p k hp) = 1 := by
  apply Subtype.ext
  apply WittVector.verschiebung_injective
  exact wittKernelDividedFrobenius_verschiebung p Q
    (wittRestrictedKernelToFull p k (wittRestrictedVOne p k hp))

theorem wittRestrictedDividedFrobenius_span_range (hp : 3 ≤ p) :
    Submodule.span B (Set.range (wittRestrictedDividedFrobenius p k hp)) = ⊤ := by
  apply top_unique
  intro a ha
  have h1 : (1 : B) ∈ Submodule.span B (Set.range (wittRestrictedDividedFrobenius p k hp)) :=
    Submodule.subset_span ⟨wittRestrictedVOne p k hp, wittRestrictedDividedFrobenius_VOne p k hp⟩
  simpa only [smul_eq_mul, mul_one] using!
    (Submodule.span B (Set.range (wittRestrictedDividedFrobenius p k hp))).smul_mem a h1

end VasiuICM
