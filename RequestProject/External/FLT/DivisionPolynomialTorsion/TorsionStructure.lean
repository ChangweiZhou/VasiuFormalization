/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see LICENSE, NOTICE and ATTRIBUTION.md in this directory.
Adapted from anthropics/fermats-last-theorem commit
6e837e75355538c7f80bab5b956861e86c4eacc2, upstream
P2M/Sol/S_AddCommGroup_nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq.lean.
Source lines: 238-378 (coprime splitting and induction over prime powers).
Modified 2026-10-09: retain the generic proved group-structure engine, split
into focused modules, replace the broad Mathlib import by specific imports,
and remove the P2M wrapper. All mathematical hypotheses are preserved.
-/
import RequestProject.External.FLT.DivisionPolynomialTorsion.TorsionStructurePrimePower

set_option autoImplicit false

noncomputable section
namespace VasiuFLT.TorsionStructure


section AbstractEngine

variable {A : Type*} [AddCommGroup A]

def torsionByMulCoprimeSplitAddEquiv (M N : ℕ) (a b : ℤ)
    (hab : (M : ℤ) * a + (N : ℤ) * b = 1) :
    Submodule.torsionBy ℤ A ((M * N : ℕ) : ℤ) ≃+
      Submodule.torsionBy ℤ A (M : ℤ) × Submodule.torsionBy ℤ A (N : ℤ) where
  toFun t :=
    (⟨((N : ℤ) * b) • (t : A), by
        have ht : ((M * N : ℕ) : ℤ) • (t : A) = 0 := by
          have h2 := t.2
          rwa [Submodule.mem_torsionBy_iff] at h2
        rw [Submodule.mem_torsionBy_iff, smul_smul,
          show (M : ℤ) * ((N : ℤ) * b) = b * ((M * N : ℕ) : ℤ) by push_cast; ring,
          ← smul_smul, ht, smul_zero]⟩,
     ⟨((M : ℤ) * a) • (t : A), by
        have ht : ((M * N : ℕ) : ℤ) • (t : A) = 0 := by
          have h2 := t.2
          rwa [Submodule.mem_torsionBy_iff] at h2
        rw [Submodule.mem_torsionBy_iff, smul_smul,
          show (N : ℤ) * ((M : ℤ) * a) = a * ((M * N : ℕ) : ℤ) by push_cast; ring,
          ← smul_smul, ht, smul_zero]⟩)
  invFun uv := ⟨(uv.1 : A) + (uv.2 : A), by
    have hu : (M : ℤ) • (uv.1 : A) = 0 := by
      have h2 := uv.1.2
      rwa [Submodule.mem_torsionBy_iff] at h2
    have hv : (N : ℤ) • (uv.2 : A) = 0 := by
      have h2 := uv.2.2
      rwa [Submodule.mem_torsionBy_iff] at h2
    rw [Submodule.mem_torsionBy_iff, smul_add,
      show ((M * N : ℕ) : ℤ) • (uv.1 : A) = 0 by
        rw [show ((M * N : ℕ) : ℤ) = (N : ℤ) * (M : ℤ) by push_cast; ring, ← smul_smul, hu,
          smul_zero],
      show ((M * N : ℕ) : ℤ) • (uv.2 : A) = 0 by
        rw [show ((M * N : ℕ) : ℤ) = (M : ℤ) * (N : ℤ) by push_cast; ring, ← smul_smul, hv,
          smul_zero],
      add_zero]⟩
  left_inv t := by
    apply Subtype.ext
    show ((N : ℤ) * b) • (t : A) + ((M : ℤ) * a) • (t : A) = (t : A)
    rw [← add_smul, show (N : ℤ) * b + (M : ℤ) * a = 1 by linarith [hab], one_smul]
  right_inv uv := by
    have hu : (M : ℤ) • (uv.1 : A) = 0 := by
      have h2 := uv.1.2
      rwa [Submodule.mem_torsionBy_iff] at h2
    have hv : (N : ℤ) • (uv.2 : A) = 0 := by
      have h2 := uv.2.2
      rwa [Submodule.mem_torsionBy_iff] at h2
    apply Prod.ext
    · apply Subtype.ext
      show ((N : ℤ) * b) • ((uv.1 : A) + (uv.2 : A)) = (uv.1 : A)
      rw [smul_add,
        show ((N : ℤ) * b) • (uv.2 : A) = 0 by
          rw [show (N : ℤ) * b = b * (N : ℤ) by ring, ← smul_smul, hv, smul_zero],
        show ((N : ℤ) * b) • (uv.1 : A) = (uv.1 : A) by
          rw [show (N : ℤ) * b = 1 - (M : ℤ) * a by linarith [hab], sub_smul, one_smul,
            show (M : ℤ) * a = a * (M : ℤ) by ring, ← smul_smul, hu, smul_zero, sub_zero],
        add_zero]
    · apply Subtype.ext
      show ((M : ℤ) * a) • ((uv.1 : A) + (uv.2 : A)) = (uv.2 : A)
      rw [smul_add,
        show ((M : ℤ) * a) • (uv.1 : A) = 0 by
          rw [show (M : ℤ) * a = a * (M : ℤ) by ring, ← smul_smul, hu, smul_zero],
        show ((M : ℤ) * a) • (uv.2 : A) = (uv.2 : A) by
          rw [show (M : ℤ) * a = 1 - (N : ℤ) * b by linarith [hab], sub_smul, one_smul,
            show (N : ℤ) * b = b * (N : ℤ) by ring, ← smul_smul, hv, smul_zero, sub_zero],
        zero_add]
  map_add' t s := by
    apply Prod.ext
    · apply Subtype.ext
      show ((N : ℤ) * b) • ((t : A) + (s : A))
        = ((N : ℤ) * b) • (t : A) + ((N : ℤ) * b) • (s : A)
      rw [smul_add]
    · apply Subtype.ext
      show ((M : ℤ) * a) • ((t : A) + (s : A))
        = ((M : ℤ) * a) • (t : A) + ((M : ℤ) * a) • (s : A)
      rw [smul_add]

theorem nonempty_torsionByMulAddEquiv_prod_of_coprime {M N : ℕ} (hcop : Nat.Coprime M N) :
    Nonempty (Submodule.torsionBy ℤ A ((M * N : ℕ) : ℤ) ≃+
      Submodule.torsionBy ℤ A (M : ℤ) × Submodule.torsionBy ℤ A (N : ℤ)) := by
  have hbez : (M : ℤ) * Nat.gcdA M N + (N : ℤ) * Nat.gcdB M N = 1 := by
    have h := Nat.gcd_eq_gcd_ab M N
    rw [Nat.Coprime.gcd_eq_one hcop] at h
    exact_mod_cast h.symm
  exact ⟨torsionByMulCoprimeSplitAddEquiv M N (Nat.gcdA M N) (Nat.gcdB M N) hbez⟩

def zmodSqCrtAddEquiv {M N : ℕ} (hcop : Nat.Coprime M N) :
    (ZMod (M * N) × ZMod (M * N)) ≃+ (ZMod M × ZMod M) × (ZMod N × ZMod N) :=
  (AddEquiv.prodCongr (ZMod.chineseRemainder hcop).toAddEquiv
    (ZMod.chineseRemainder hcop).toAddEquiv).trans
    (AddEquiv.prodProdProdComm (ZMod M) (ZMod N) (ZMod M) (ZMod N))

theorem nonempty_zmodSqAddEquiv_torsionBy_mul_of_coprime {M N : ℕ} (hcop : Nat.Coprime M N)
    (hM : Nonempty ((ZMod M × ZMod M) ≃+ Submodule.torsionBy ℤ A (M : ℤ)))
    (hN : Nonempty ((ZMod N × ZMod N) ≃+ Submodule.torsionBy ℤ A (N : ℤ))) :
    Nonempty ((ZMod (M * N) × ZMod (M * N)) ≃+ Submodule.torsionBy ℤ A ((M * N : ℕ) : ℤ)) := by
  obtain ⟨eM⟩ := hM
  obtain ⟨eN⟩ := hN
  obtain ⟨eT⟩ := nonempty_torsionByMulAddEquiv_prod_of_coprime (A := A) hcop
  exact ⟨((zmodSqCrtAddEquiv hcop).trans (AddEquiv.prodCongr eM eN)).trans eT.symm⟩

end AbstractEngine

theorem nonempty_zmodSqAddEquiv_torsionBy_one {A : Type*} [AddCommGroup A] :
    Nonempty ((ZMod 1 × ZMod 1) ≃+ Submodule.torsionBy ℤ A ((1 : ℕ) : ℤ)) := by
  haveI : Subsingleton (Submodule.torsionBy ℤ A ((1 : ℕ) : ℤ)) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx := x.2; have hy := y.2
    rw [Submodule.mem_torsionBy_iff] at hx hy
    simp only [Nat.cast_one, one_smul] at hx hy
    rw [hx, hy]
  refine ⟨AddEquiv.ofBijective (0 : ZMod 1 × ZMod 1 →+ Submodule.torsionBy ℤ A ((1 : ℕ) : ℤ)) ⟨?_, ?_⟩⟩
  · intro a b _; exact Subsingleton.elim a b
  · intro y; exact ⟨0, Subsingleton.elim _ _⟩

end VasiuFLT.TorsionStructure

namespace VasiuFLT
open TorsionStructure in
/-- The full family of divisor-torsion cardinalities determines the rank-two
torsion group. The cardinality at `n` alone is not a sufficient hypothesis. -/
theorem nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq
    {A : Type*} [AddCommGroup A] {n : ℕ} (hn : n ≠ 0)
    (hcard : ∀ d : ℕ, d ∣ n → Nat.card (Submodule.torsionBy ℤ A d) = d ^ 2) :
    Nonempty (ZMod n × ZMod n ≃+ Submodule.torsionBy ℤ A n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
      have hc : Nat.card (Submodule.torsionBy ℤ A ((p ^ k : ℕ) : ℤ)) = p ^ (2 * k) := by
        rw [hcard (p ^ k) dvd_rfl, ← pow_mul, Nat.mul_comm]
      have hcp : Nat.card (Submodule.torsionBy ℤ A (p : ℤ)) = p ^ 2 :=
        hcard p (dvd_pow_self p hk.ne')
      exact nonempty_zmodPowSqAddEquiv_torsionBy_of_card_pow hp hk.ne' hc hcp
  | zero => exact absurd rfl hn
  | one => exact nonempty_zmodSqAddEquiv_torsionBy_one
  | coprime a b _ _ hab iha ihb =>
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hn
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hn
      exact nonempty_zmodSqAddEquiv_torsionBy_mul_of_coprime hab
        (iha ha0 fun d hd => hcard d (hd.mul_right b))
        (ihb hb0 fun d hd => hcard d (hd.mul_left a))

end VasiuFLT
