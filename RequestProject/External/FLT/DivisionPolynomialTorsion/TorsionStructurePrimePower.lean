/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see LICENSE, NOTICE and ATTRIBUTION.md in this directory.
Adapted from anthropics/fermats-last-theorem commit
6e837e75355538c7f80bab5b956861e86c4eacc2, upstream
P2M/Sol/S_AddCommGroup_nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq.lean.
Source lines: 12-234 (prime-power group-structure engine).
Modified 2026-10-09: retain the generic proved group-structure engine, split
into focused modules, replace the broad Mathlib import by specific imports,
and remove the P2M wrapper. All mathematical hypotheses are preserved.
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

set_option autoImplicit false

noncomputable section
namespace VasiuFLT.TorsionStructure

theorem nonempty_zmodSqAddEquiv_of_card_eq_sq {p : ℕ} (hp : p.Prime)
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    (hcard : Nat.card M = p ^ 2) :
    Nonempty ((ZMod p × ZMod p) ≃+ M) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite M :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.ne_zero)
  haveI : Module.Finite (ZMod p) M := Module.Finite.of_finite
  have hfr : Module.finrank (ZMod p) M = 2 := by
    have hcard2 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := M)
    rw [hcard, Nat.card_zmod] at hcard2
    exact (Nat.pow_right_injective hp.two_le hcard2).symm
  exact ⟨((Module.finBasisOfFinrankEq (ZMod p) M hfr).equivFun.trans
    (LinearEquiv.finTwoArrow (R := ZMod p) (M := ZMod p))).symm.toAddEquiv⟩

section AbstractEngine

variable {A : Type*} [AddCommGroup A]

private def pSmulHom (M : Type*) [AddCommGroup M] (p : ℕ) : M →+ M :=
  AddMonoidHom.mk' (fun t => p • t) fun a b => smul_add p a b

private lemma pSmulHom_apply (M : Type*) [AddCommGroup M] (p : ℕ) (t : M) :
    pSmulHom M p t = p • t := rfl

private def pSmulHomKerEquivTorsionBy (M : Type*) [AddCommGroup M] (p : ℕ) :
    (pSmulHom M p).ker ≃ Submodule.torsionBy ℤ M (p : ℤ) where
  toFun T := ⟨(T : M), by
    have hT := T.2
    rw [AddMonoidHom.mem_ker, pSmulHom_apply] at hT
    rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul ℤ p ((T : M))]
    exact hT⟩
  invFun T := ⟨(T : M), by
    have hT := T.2
    rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul ℤ p ((T : M))] at hT
    rw [AddMonoidHom.mem_ker, pSmulHom_apply]
    exact hT⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem forall_exists_zsmul_pair_of_step {M : Type*} [AddCommGroup M] {p k : ℕ} {x y : M}
    (hexp : ∀ t : M, p ^ k • t = 0)
    (hstep : ∀ t : M, ∃ (a b : ℤ) (s : M), t = a • x + b • y + (p : ℤ) • s) :
    ∀ t : M, ∃ a b : ℤ, t = a • x + b • y := by
  have hiter : ∀ (j : ℕ) (t : M), ∃ (a b : ℤ) (s : M),
      t = a • x + b • y + ((p : ℤ)) ^ j • s := by
    intro j
    induction j with
    | zero =>
      intro t
      exact ⟨0, 0, t, by simp⟩
    | succ j ih =>
      intro t
      obtain ⟨a, b, s, hs⟩ := ih t
      obtain ⟨a', b', s', hs'⟩ := hstep s
      refine ⟨a + (p : ℤ) ^ j * a', b + (p : ℤ) ^ j * b', s', ?_⟩
      calc t = a • x + b • y + (p : ℤ) ^ j • s := hs
        _ = a • x + b • y + (p : ℤ) ^ j • (a' • x + b' • y + (p : ℤ) • s') := by rw [← hs']
        _ = a • x + b • y + (((p : ℤ) ^ j * a') • x + ((p : ℤ) ^ j * b') • y
              + ((p : ℤ) ^ j * (p : ℤ)) • s') := by
            rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        _ = (a + (p : ℤ) ^ j * a') • x + (b + (p : ℤ) ^ j * b') • y
              + (p : ℤ) ^ (j + 1) • s' := by
            rw [add_smul, add_smul, pow_succ]
            abel
  intro t
  obtain ⟨a, b, s, hs⟩ := hiter k t
  refine ⟨a, b, ?_⟩
  have hzero : ((p : ℤ)) ^ k • s = 0 := by
    have hcast : ((p : ℤ)) ^ k • s = (p ^ k : ℕ) • s := by
      rw [← Nat.cast_pow, natCast_zsmul]
    rw [hcast]
    exact hexp s
  rw [hs, hzero, add_zero]

theorem nonempty_zmodPowSqAddEquiv_of_span_pair {n : ℕ} (hn : n ≠ 0)
    (M : Type*) [AddCommGroup M] [Module (ZMod n) M]
    (hcard : Nat.card M = n ^ 2) (x y : M)
    (hgen : ∀ t : M, ∃ a b : ℤ, t = a • x + b • y) :
    Nonempty ((ZMod n × ZMod n) ≃+ M) := by
  haveI : NeZero n := ⟨hn⟩
  haveI : Finite M := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hn)
  let f : (ZMod n × ZMod n) →+ M := AddMonoidHom.mk' (fun c => c.1 • x + c.2 • y) (by
    intro c d
    show (c.1 + d.1) • x + (c.2 + d.2) • y = (c.1 • x + c.2 • y) + (d.1 • x + d.2 • y)
    rw [add_smul, add_smul]
    abel)
  have hfsurj : Function.Surjective f := by
    intro t
    obtain ⟨a, b, ht⟩ := hgen t
    refine ⟨((a : ZMod n), (b : ZMod n)), ?_⟩
    show ((a : ℤ) : ZMod n) • x + ((b : ℤ) : ZMod n) • y = t
    rw [Int.cast_smul_eq_zsmul (ZMod n) a x, Int.cast_smul_eq_zsmul (ZMod n) b y, ht]
  have hcards : Nat.card (ZMod n × ZMod n) = Nat.card M := by
    rw [Nat.card_prod, Nat.card_zmod, hcard]
    ring
  exact ⟨AddEquiv.ofBijective f
    ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hfsurj, hcards⟩)⟩

theorem nonempty_zmodPowSqAddEquiv_of_card_pow {p : ℕ} (hp : p.Prime) (k : ℕ)
    (M : Type*) [AddCommGroup M]
    (hexp : ∀ t : M, p ^ k • t = 0)
    (hcard : Nat.card M = p ^ (2 * k))
    (hcardp : Nat.card (Submodule.torsionBy ℤ M (p : ℤ)) = p ^ 2) :
    Nonempty ((ZMod (p ^ k) × ZMod (p ^ k)) ≃+ M) := by
  haveI : Finite M :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  ·

    exfalso
    have h1 : Nat.card M = 1 := by simpa using! hcard
    have hle : Nat.card (Submodule.torsionBy ℤ M (p : ℤ)) ≤ Nat.card M :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [hcardp, h1] at hle
    exact absurd (le_trans (Nat.pow_le_pow_left hp.two_le 2) hle) (by norm_num)
  ·
    set K : AddSubgroup M := (pSmulHom M p).ker with hKdef
    set R : AddSubgroup M := (pSmulHom M p).range with hRdef
    haveI : Nonempty R := ⟨0⟩

    have hKcard : Nat.card K = p ^ 2 := by
      rw [hKdef, Nat.card_congr (pSmulHomKerEquivTorsionBy M p)]
      exact hcardp

    have hMK : Nat.card K * K.index = Nat.card M := AddSubgroup.card_mul_index K
    have hKR : K.index = Nat.card R := by
      rw [hKdef, hRdef]
      exact AddSubgroup.index_ker (pSmulHom M p)
    have hMR : Nat.card R * R.index = Nat.card M := AddSubgroup.card_mul_index R
    have hRQ : R.index = Nat.card (M ⧸ R) := AddSubgroup.index_eq_card R
    have hRpos : 0 < Nat.card R := Nat.card_pos
    have hQcard : Nat.card (M ⧸ R) = p ^ 2 := by
      have h1 : Nat.card K * Nat.card R = Nat.card M := by rw [← hKR]; exact hMK
      have h2 : Nat.card R * Nat.card (M ⧸ R) = Nat.card M := by rw [← hRQ]; exact hMR
      have h3 : Nat.card R * Nat.card (M ⧸ R) = Nat.card R * Nat.card K := by
        rw [h2, ← h1, mul_comm]
      rw [Nat.eq_of_mul_eq_mul_left hRpos h3, hKcard]

    have hQkill : ∀ q : M ⧸ R, p • q = 0 := by
      intro q
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective R q
      rw [← map_nsmul]
      have hmem : p • t ∈ R := by
        rw [hRdef]
        exact AddMonoidHom.mem_range.mpr ⟨t, pSmulHom_apply M p t⟩
      rwa [← QuotientAddGroup.ker_mk' R, AddMonoidHom.mem_ker] at hmem

    obtain ⟨E⟩ : Nonempty ((ZMod p × ZMod p) ≃+ (M ⧸ R)) := by
      letI : Module (ZMod p) (M ⧸ R) := AddCommGroup.zmodModule hQkill
      exact nonempty_zmodSqAddEquiv_of_card_eq_sq hp (M ⧸ R) hQcard

    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective R (E ((1 : ZMod p), (0 : ZMod p)))
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk'_surjective R (E ((0 : ZMod p), (1 : ZMod p)))

    have hstep : ∀ t : M, ∃ (a b : ℤ) (s : M), t = a • x + b • y + (p : ℤ) • s := by
      intro t
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective ((E.symm ((QuotientAddGroup.mk' R) t)).1)
      obtain ⟨b, hb⟩ := ZMod.intCast_surjective ((E.symm ((QuotientAddGroup.mk' R) t)).2)
      have hxy : (QuotientAddGroup.mk' R) (a • x + b • y) = (QuotientAddGroup.mk' R) t := by
        rw [map_add, map_zsmul, map_zsmul, hx, hy, ← map_zsmul E, ← map_zsmul E, ← map_add E]
        have hpair : a • ((1 : ZMod p), (0 : ZMod p)) + b • ((0 : ZMod p), (1 : ZMod p))
            = E.symm ((QuotientAddGroup.mk' R) t) := by
          apply Prod.ext
          · simpa [Int.smul_one_eq_cast] using! ha
          · simpa [Int.smul_one_eq_cast] using! hb
        rw [hpair, AddEquiv.apply_symm_apply]
      have h0 : (QuotientAddGroup.mk' R) (t - (a • x + b • y)) = 0 := by
        rw [map_sub, hxy, sub_self]
      have hmem : t - (a • x + b • y) ∈ R := by
        rwa [← QuotientAddGroup.ker_mk' R, AddMonoidHom.mem_ker]
      rw [hRdef] at hmem
      obtain ⟨s, hs⟩ := AddMonoidHom.mem_range.mp hmem
      rw [pSmulHom_apply] at hs
      refine ⟨a, b, s, ?_⟩
      rw [natCast_zsmul, hs]
      abel

    have hgen : ∀ t : M, ∃ a b : ℤ, t = a • x + b • y :=
      forall_exists_zsmul_pair_of_step hexp hstep
    letI : Module (ZMod (p ^ k)) M := AddCommGroup.zmodModule hexp
    exact nonempty_zmodPowSqAddEquiv_of_span_pair (pow_ne_zero k hp.ne_zero) M
      (by rw [hcard, show 2 * k = k * 2 from Nat.mul_comm 2 k, pow_mul]) x y hgen

def torsionByPowPTorsionEquiv (p k : ℕ) (hk : k ≠ 0) :
    (Submodule.torsionBy ℤ (Submodule.torsionBy ℤ A ((p ^ k : ℕ) : ℤ)) (p : ℤ)) ≃
      (Submodule.torsionBy ℤ A (p : ℤ)) where
  toFun T := ⟨((T : Submodule.torsionBy ℤ A ((p ^ k : ℕ) : ℤ)) : A), by
    have hT := T.2
    rw [Submodule.mem_torsionBy_iff] at hT
    rw [Submodule.mem_torsionBy_iff]
    exact congrArg Subtype.val hT⟩
  invFun T := ⟨⟨(T : A), by
      rw [Submodule.mem_torsionBy_iff]
      have hT : (p : ℤ) • (T : A) = 0 := by
        have := T.2
        rwa [Submodule.mem_torsionBy_iff] at this
      have hkk : ((p ^ k : ℕ) : ℤ) = ((p ^ (k - 1) : ℕ) : ℤ) * (p : ℤ) := by
        push_cast
        rw [← pow_succ]
        congr 1
        omega
      rw [hkk, mul_smul, hT, smul_zero]⟩, by
    rw [Submodule.mem_torsionBy_iff]
    apply Subtype.ext
    have hT : (p : ℤ) • (T : A) = 0 := by
      have := T.2
      rwa [Submodule.mem_torsionBy_iff] at this
    exact hT⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

theorem nonempty_zmodPowSqAddEquiv_torsionBy_of_card_pow {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hk : k ≠ 0)
    (hcard : Nat.card (Submodule.torsionBy ℤ A ((p ^ k : ℕ) : ℤ)) = p ^ (2 * k))
    (hcardp : Nat.card (Submodule.torsionBy ℤ A (p : ℤ)) = p ^ 2) :
    Nonempty ((ZMod (p ^ k) × ZMod (p ^ k)) ≃+ Submodule.torsionBy ℤ A ((p ^ k : ℕ) : ℤ)) := by
  refine nonempty_zmodPowSqAddEquiv_of_card_pow hp k _ ?_ hcard ?_
  · intro t
    rw [← Nat.cast_smul_eq_nsmul ℤ (p ^ k) t]
    exact Submodule.smul_torsionBy _ t
  · rw [← hcardp]
    exact Nat.card_congr (torsionByPowPTorsionEquiv p k hk)

end AbstractEngine
end VasiuFLT.TorsionStructure
