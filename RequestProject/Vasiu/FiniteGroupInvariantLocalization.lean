import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Ring.Action.Group
import Mathlib.RingTheory.Invariant.Defs

/-! finite invariant localization, without division by the group
order or a regularity assumption. 
The local action maps are produced from localization, not assumed.
The final theorem is the surjectivity/numerator part of the fixed-ring
localization equivalence. -/
noncomputable section
namespace VasiuICM.FiniteInvariantLocalization
variable {G A S : Type*} [Group G] [Finite G] [CommRing A]
  [MulSemiringAction G A] [CommRing S] [Algebra A S]
variable (s : A) [IsLocalization.Away s S] (hs : ∀ g : G, g • s = s)
include hs

/-- The given action preserves the denominator submonoid. -/
theorem action_preserves_powers (g : G) :
    Submonoid.powers s ≤ (Submonoid.powers s).comap
      (MulSemiringAction.toRingHom G A g) := by
  intro x hx
  obtain ⟨n, rfl⟩ := hx
  change (MulSemiringAction.toRingHom G A g) (s ^ n) ∈ Submonoid.powers s
  rw [map_pow]
  change (g • s) ^ n ∈ Submonoid.powers s
  rw [hs g]
  exact ⟨n, rfl⟩

/-- Actual localization map induced by each group element. -/
def awayActionMap (g : G) : S →+* S :=
  IsLocalization.map S (MulSemiringAction.toRingHom G A g)
    (action_preserves_powers s hs g)

@[simp] theorem awayActionMap_algebraMap (g : G) (a : A) :
    awayActionMap (S:=S) s hs g (algebraMap A S a) =
      algebraMap A S (g • a) :=
  IsLocalization.map_eq (action_preserves_powers s hs g) a

/-- Clearing finitely many localization equalities produces one genuinely
fixed numerator. This retains zero divisors and nilpotents. -/
theorem exists_fixed_numerator_multiple (a : A)
    (ha : ∀ g : G, algebraMap A S (g • a) = algebraMap A S a) :
    ∃ K : ℕ, ∀ g : G, g • (s ^ K * a) = s ^ K * a := by
  classical
  letI := Fintype.ofFinite G
  have hex : ∀ g : G, ∃ k : ℕ, s ^ k * (g • a) = s ^ k * a :=
    fun g => IsLocalization.Away.exists_of_eq s (ha g)
  choose k hk using hex
  let K := Finset.univ.sup k
  have hle (g : G) : k g ≤ K := Finset.le_sup (f:=k) (Finset.mem_univ g)
  refine ⟨K, fun g => ?_⟩
  change (MulSemiringAction.toRingHom G A g) (s ^ K * a) = s ^ K * a
  rw [map_mul, map_pow]
  change (g • s) ^ K * (g • a) = s ^ K * a
  rw [hs g]
  calc
    s ^ K * (g • a) = s ^ (K-k g) * (s ^ (k g) * (g • a)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle g)]
    _ = s ^ (K-k g) * (s ^ (k g) * a) := by rw [hk g]
    _ = s ^ K * a := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle g)]

/-- Every fixed element of the actual localized ring admits a fraction
with genuinely fixed numerator and an invariant-power denominator. -/
theorem fixed_localized_exists_fixed_fraction (z : S)
    (hz : ∀ g : G, awayActionMap (S:=S) s hs g z = z) :
    ∃ (n : ℕ) (a : A), (∀ g : G, g • a = a) ∧
      z * algebraMap A S s ^ n = algebraMap A S a := by
  classical
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s z
  have hfixedImage (g : G) : algebraMap A S (g • a) = algebraMap A S a := by
    have hh := congrArg (awayActionMap (S:=S) s hs g) ha
    simp only [map_mul, map_pow, awayActionMap_algebraMap, hs g, hz g] at hh
    exact hh.symm.trans ha
  obtain ⟨K, hK⟩ := exists_fixed_numerator_multiple (S:=S) s hs a hfixedImage
  refine ⟨n+K, s^K*a, hK, ?_⟩
  calc
    z * algebraMap A S s ^ (n+K) =
        (z * algebraMap A S s ^ n) * algebraMap A S s ^ K := by
      rw [pow_add, mul_assoc]
    _ = algebraMap A S a * algebraMap A S s ^ K := by rw [ha]
    _ = algebraMap A S (s^K*a) := by rw [map_mul, map_pow, mul_comm]

/-- Equivalent literal `mk'` form, ready for the inclusion of localized
invariants. Its numerator is fixed before localization. -/
theorem fixed_localized_exists_mk' (z : S)
    (hz : ∀ g : G, awayActionMap (S:=S) s hs g z = z) :
    ∃ (n : ℕ) (a : A), (∀ g : G, g • a = a) ∧
      z = IsLocalization.mk' S a (⟨s^n, ⟨n,rfl⟩⟩ : Submonoid.powers s) := by
  obtain ⟨n,a,ha,hza⟩ := fixed_localized_exists_fixed_fraction s hs z hz
  refine ⟨n,a,ha, ?_⟩
  symm
  apply (IsLocalization.mk'_eq_iff_eq_mul).mpr
  simpa only [map_pow] using! hza.symm

end VasiuICM.FiniteInvariantLocalization
#print axioms VasiuICM.FiniteInvariantLocalization.exists_fixed_numerator_multiple
#print axioms VasiuICM.FiniteInvariantLocalization.fixed_localized_exists_fixed_fraction
#print axioms VasiuICM.FiniteInvariantLocalization.fixed_localized_exists_mk'
