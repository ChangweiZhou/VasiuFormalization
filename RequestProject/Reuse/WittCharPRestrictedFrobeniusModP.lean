import RequestProject.Reuse.WittCharPRestrictedOperators
import RequestProject.Reuse.WittCoefficientCanonicalDelta
import RequestProject.Reuse.FrobeniusModPrimeSquareDecomposition

/-! Frobenius congruence modulo the native prime ideal of characteristic-p restricted Witt rings. -/
noncomputable section
universe uA uK
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN
local notation "δ" => wittCharPResidueSection p A k ρ hρ N hN
local notation "F" => wittCharPRestrictedFrobenius p A k ρ hρ N hN
local notation "V" => wittCharPRestrictedVerschiebung p A k ρ hρ N hN

/-- The actual canonical section with codomain restricted to the constructed subring. -/
def wittCharPRestrictedSection : WittVector p k →+* B :=
  (wittCharPResidueSection p A k ρ hρ N hN).codRestrict B (fun a => by
    refine ⟨a, ?_⟩
    simpa only [sub_self] using! wittIdealRestricted_zero p A (RingHom.ker ρ))

/-- Restricted-ideal elements belong to the same ring, using the zero section witness. -/
def wittCharPRestrictedIdealElement (v : WittVector p A)
    (hv : wittIdealRestricted p A (RingHom.ker ρ) v) : B :=
  ⟨v, by
    refine ⟨0, ?_⟩
    simpa only [map_zero, sub_zero] using! hv⟩

theorem wittCharPRestrictedSection_frobenius_mod (a : WittVector p k) :
    F (wittCharPRestrictedSection p A k ρ hρ N hN a) -
      (wittCharPRestrictedSection p A k ρ hρ N hN a) ^ p ∈ Ideal.span {(p : B)} := by
  obtain ⟨b, hb⟩ := wittCoefficient_frobenius_dvd p k a
  apply Ideal.mem_span_singleton.mpr
  refine ⟨wittCharPRestrictedSection p A k ρ hρ N hN b, ?_⟩
  apply Subtype.ext
  change WittVector.frobenius (δ a) - (δ a) ^ p = (p : WittVector p A) * δ b
  rw [← wittCharPResidueSection_frobenius]
  have he := congrArg δ hb
  simpa only [map_sub, map_pow, map_mul, map_natCast] using! he

theorem wittCharPRestricted_verschiebung_mul (x y : B) :
    V x * V y = (p : B) * V (x * y) := by
  apply Subtype.ext
  change WittVector.verschiebung (x : WittVector p A) *
      WittVector.verschiebung (y : WittVector p A) =
    (p : WittVector p A) * WittVector.verschiebung ((x : WittVector p A) * (y : WittVector p A))
  rw [← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung]
  have he : (x : WittVector p A) * ((y : WittVector p A) * p) =
      p • ((x : WittVector p A) * (y : WittVector p A)) := by
    rw [nsmul_eq_mul]
    ring
  rw [he, map_nsmul, nsmul_eq_mul]

/-- All divisibility witnesses lie in the native restricted ring, including at p = 2. -/
theorem wittCharPRestricted_frobenius_mod_p (w : B) :
    F w - w ^ p ∈ Ideal.span {(p : B)} := by
  obtain ⟨a, ha⟩ := w.property
  let v : WittVector p A := (w : WittVector p A) - δ a
  have hv : wittIdealRestricted p A (RingHom.ker ρ) v := ha
  let s : B := wittCharPRestrictedSection p A k ρ hρ N hN a
  let c : B := wittCharPRestrictedIdealElement p A k ρ hρ N hN
    (WittVector.teichmuller p (v.coeff 0))
    (wittIdealRestricted_teichmuller p A (RingHom.ker ρ) _ (hv.1 0))
  let x : B := wittCharPRestrictedIdealElement p A k ρ hρ N hN
    (v.shift 1) (wittIdealRestricted_shift p A (RingHom.ker ρ) v hv)
  have hw : w = (s + c) + V x := by
    apply Subtype.ext
    change (w : WittVector p A) = (δ a + WittVector.teichmuller p (v.coeff 0)) +
      WittVector.verschiebung (v.shift 1)
    rw [add_assoc, wittTeichmuller_shift_decomposition]
    dsimp [v]
    abel
  have hc : F c = c ^ p := by
    apply Subtype.ext
    change WittVector.frobenius (WittVector.teichmuller p (v.coeff 0)) =
      (WittVector.teichmuller p (v.coeff 0)) ^ p
    rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
    change WittVector.teichmuller p ((v.coeff 0) ^ p) =
      (WittVector.teichmuller p (v.coeff 0)) ^ p
    exact map_pow (WittVector.teichmuller p) _ _
  have hs := wittCharPRestrictedSection_frobenius_mod p A k ρ hρ N hN a
  have hsc : F (s + c) - (s + c) ^ p ∈ Ideal.span {(p : B)} := by
    let J : Ideal B := Ideal.span {(p : B)}
    by_cases hp : IsUnit (p : B)
    · have htop : J = ⊤ := Ideal.span_singleton_eq_top.mpr hp
      change _ ∈ J
      rw [htop]
      trivial
    let q := Ideal.Quotient.mk J
    letI : CharP (B ⧸ J) p := CharP.quotient B p hp
    have hqs : q (F s) = (q s) ^ p := by
      have he := Ideal.Quotient.eq_zero_iff_mem.mpr hs
      change q (F s - s ^ p) = 0 at he
      rwa [map_sub, map_pow, sub_eq_zero] at he
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (F (s + c) - (s + c) ^ p) = 0
    rw [map_sub, map_add, map_add, map_pow, map_add, add_pow_char, hqs, hc, map_pow]
    ring
  rw [hw]
  apply frobenius_mod_prime_of_square_decomposition p B F (s + c) (V x) hsc
  · rw [(wittCharPRestricted_frobenius_verschiebung p A k ρ hρ N hN x).1, mul_comm]
    exact Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
  · rw [pow_two, wittCharPRestricted_verschiebung_mul]
    exact Ideal.mem_span_singleton.mpr ⟨V (x * x), rfl⟩
end VasiuICM
