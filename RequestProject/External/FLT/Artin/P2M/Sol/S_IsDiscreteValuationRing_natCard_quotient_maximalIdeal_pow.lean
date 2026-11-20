import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_IsDiscreteValuationRing_natCard_quotient_maximalIdeal_pow.lean` (source SHA-256 `6f76cbc626d342f2779e8b183fab1a6dad411281d2bd56e3199c111db827e710`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_IsDiscreteValuationRing_natCard_quotient_maximalIdeal_pow

set_option autoImplicit false

open scoped NNReal

open IsLocalRing in
theorem solution {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (n : ℕ) :
    Nat.card (R ⧸ IsLocalRing.maximalIdeal R ^ n) = Nat.card (IsLocalRing.ResidueField R) ^ n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {π} := hπ.maximalIdeal_eq
  have hpow : ∀ k : ℕ, IsLocalRing.maximalIdeal R ^ k = Ideal.span {π ^ k} := fun k => by rw [hmax, Ideal.span_singleton_pow]
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    haveI : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Nat.card_of_subsingleton (0 : R ⧸ (⊤ : Ideal R))
  | succ n ih =>

    set T : Submodule R R := IsLocalRing.maximalIdeal R ^ (n + 1) with hT
    set S : Submodule R R := IsLocalRing.maximalIdeal R ^ n with hS
    have hTS : T ≤ S := Ideal.pow_le_pow_right (Nat.le_succ n)
    have hmul := Submodule.card_quotient_mul_card_quotient S T hTS

    let f : R →ₗ[R] R ⧸ T := T.mkQ ∘ₗ LinearMap.lsmul R R (π ^ n)
    have hf : ∀ r, f r = T.mkQ (π ^ n * r) := fun r => rfl
    have hker : LinearMap.ker f = IsLocalRing.maximalIdeal R := by
      ext r
      rw [LinearMap.mem_ker, hf, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hT, hpow, hmax,
        Ideal.mem_span_singleton, Ideal.mem_span_singleton, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n hπ0)]
    have hrange : LinearMap.range f = Submodule.map T.mkQ S := by
      ext y
      constructor
      · rintro ⟨r, rfl⟩
        refine ⟨π ^ n * r, ?_, rfl⟩
        show π ^ n * r ∈ S
        rw [hS, hpow, Ideal.mem_span_singleton]; exact dvd_mul_right _ _
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ S := hx
        rw [hS, hpow, Ideal.mem_span_singleton] at hx'
        obtain ⟨r, rfl⟩ := hx'
        exact ⟨r, rfl⟩
    let g : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] R ⧸ T := (IsLocalRing.maximalIdeal R).liftQ f hker.ge
    have hginj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ hker.le
    have hgrange : LinearMap.range g = Submodule.map T.mkQ S := by
      rw [Submodule.range_liftQ, hrange]
    have hcardS : Nat.card (Submodule.map T.mkQ S) = Nat.card (IsLocalRing.ResidueField R) := by
      rw [← hgrange]
      exact (Nat.card_congr (LinearEquiv.ofInjective g hginj).toEquiv).symm
    rw [← hmul, hcardS, ih, pow_succ, mul_comm]
