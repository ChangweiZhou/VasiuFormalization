import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! A local denominator obstruction produces a DVR in a Noetherian normal
local domain. The determinant-trick argument follows the pinned Mathlib proof
of maximalIdeal_isPrincipal_of_isDedekindDomain, but takes the actual denominator
relation instead of dimension-one/Dedekind hypotheses. No separator or
height-one-existence assertion is assumed. -/
noncomputable section
open IsLocalRing
namespace VasiuICM.NormalFractionSeparator
variable (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A]
  [IsNoetherianRing A] [IsIntegrallyClosed A]

theorem maximalIdeal_principal_of_denominator
    (a b : A) (ha : a ≠ 0) (hb : b ∉ Ideal.span {a})
    (hcolon : ∀ m ∈ maximalIdeal A, ∃ k : A, k * a = b * m) :
    (maximalIdeal A).IsPrincipal := by
  have hma : a ∈ maximalIdeal A := by
    change ¬ IsUnit a
    intro hu
    apply hb
    rw [Ideal.span_singleton_eq_top.mpr hu]
    trivial
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (Ideal.zero_mem _)
  let K := FractionRing A
  let x : K := algebraMap A K b / algebraMap A K a
  let M := Submodule.map (Algebra.linearMap A K) (maximalIdeal A)
  have haK : algebraMap A K a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha
  by_cases hx : ∀ y ∈ M, x * y ∈ M
  · have hi : IsIntegral A x := isIntegral_of_smul_mem_submodule M (by
      rw [Submodule.ne_bot_iff]
      exact ⟨_, ⟨a, hma, rfl⟩, haK⟩)
      (Submodule.FG.map _ (IsNoetherian.noetherian _)) x hx
    obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    apply False.elim
    apply hb
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨y, ?_⟩
    apply IsFractionRing.injective A K
    rw [map_mul, e, div_mul_cancel₀ _ haK]
  · have ht :
        (M.map (DistribSMul.toLinearMap A K x)).comap (Algebra.linearMap A K) = ⊤ := by
      contrapose! hx with h
      rintro m' ⟨m, hm, rfl : algebraMap A K m = m'⟩
      obtain ⟨k, hk⟩ := hcolon m hm
      have hk' : x * algebraMap A K m = algebraMap A K k := by
        rw [← mul_div_right_comm, ← map_mul, ← hk, map_mul,
          mul_div_cancel_right₀ _ haK]
      exact ⟨k, le_maximalIdeal h ⟨_, ⟨_, hm, rfl⟩, hk'⟩, hk'.symm⟩
    obtain ⟨y, hy, hby⟩ : ∃ y ∈ maximalIdeal A, b * y = a := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_comap] at ht
      obtain ⟨_, ⟨y, hy, rfl⟩, hy' : x * algebraMap A K y = algebraMap A K 1⟩ := ht
      rw [map_one, ← mul_div_right_comm, div_eq_one_iff_eq haK, ← map_mul] at hy'
      exact ⟨y, hy, IsFractionRing.injective A K hy'⟩
    refine ⟨⟨y, ?_⟩⟩
    apply le_antisymm
    · intro m hm
      obtain ⟨k, hk⟩ := hcolon m hm
      rw [← hby, mul_comm, mul_assoc] at hk
      rw [← mul_left_cancel₀ hb0 hk, mul_comm]
      exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
    · rwa [Submodule.span_le, Set.singleton_subset_iff]

theorem dvr_of_denominator
    (a b : A) (ha : a ≠ 0) (hb : b ∉ Ideal.span {a})
    (hcolon : ∀ m ∈ maximalIdeal A, ∃ k : A, k * a = b * m) :
    IsDiscreteValuationRing A := by
  have hnf : ¬ IsField A := by
    intro hf
    letI : Field A := hf.toField
    have hu : IsUnit a := isUnit_iff_ne_zero.mpr ha
    apply hb
    rw [Ideal.span_singleton_eq_top.mpr hu]
    trivial
  exact ((IsDiscreteValuationRing.TFAE A hnf).out 4 0 rfl rfl).mp
    (maximalIdeal_principal_of_denominator A a b ha hb hcolon)

end VasiuICM.NormalFractionSeparator
#print axioms VasiuICM.NormalFractionSeparator.maximalIdeal_principal_of_denominator
#print axioms VasiuICM.NormalFractionSeparator.dvr_of_denominator
