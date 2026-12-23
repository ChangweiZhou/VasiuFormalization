import RequestProject.Vasiu.StandardModularGL2PrimeToPPrincipalLevel
import RequestProject.Vasiu.StandardModularGL2PrincipalLevelTorsion

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Rational torsion-freeness of the prime-to-p modular level

This module proves that the rational arithmetic subgroup cut out by the
assembled level `H_p K^p(3)` is torsion-free.  The proof recovers an integral
matrix congruent to the identity modulo `3` from the away-from-`p` condition
using `Nat.Coprime 3 p`, then applies the rank-two Minkowski theorem.
-/

open IsDedekindDomain

namespace VasiuICM

open GeneralLinearCoordinate


theorem prime_place_ne_fixed
    (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : r ≠ p) :
    ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨r, hr⟩).asIdeal ≠
      Ideal.span {(p : ℤ)} := by
  intro h
  let vr : HeightOneSpectrum ℤ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨r, hr⟩
  have intEquivHom_eq :
      (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom = RingHom.id ℤ :=
    Subsingleton.elim _ _
  have hnat : Rat.HeightOneSpectrum.natGenerator vr = r := by
    exact congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply ⟨r, hr⟩)
  have hspan := Rat.HeightOneSpectrum.span_natGenerator vr
  rw [hnat, show vr.asIdeal = Ideal.span {(p : ℤ)} from h] at hspan
  have hmap :
      Ideal.map (Rat.IsIntegralClosure.intEquiv ℤ)
          (Ideal.span {(p : ℤ)}) = Ideal.span {(p : ℤ)} := by
    change Ideal.map (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom
      (Ideal.span {(p : ℤ)}) = Ideal.span {(p : ℤ)}
    rw [intEquivHom_eq, Ideal.map_id]
  rw [hmap] at hspan
  have hrmem : (r : ℤ) ∈ Ideal.span {(r : ℤ)} :=
    Ideal.subset_span (by simp)
  rw [hspan] at hrmem
  have hpdivrZ : (p : ℤ) ∣ (r : ℤ) :=
    (Ideal.mem_span_singleton).mp hrmem
  have hpdivr : p ∣ r := by exact_mod_cast hpdivrZ
  rcases (Nat.dvd_prime hr).mp hpdivr with hp1 | hpr
  · exact hp.ne_one hp1
  · exact hne hpr.symm

theorem rational_mem_awayFromPIntegralSet_isInt_of_coprime_den
    (p : ℕ) (hp : p.Prime) (q : ℚ)
    (hq : algebraMap ℚ (RationalAwayFromPAdeleRing p hp) q ∈
      rationalAwayFromPIntegralSet p hp)
    (hcop : q.den.Coprime p) :
    q.isInt := by
  rw [Rat.isInt, Nat.beq_eq_true_eq]
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro r hr hrd
  have hrnep : r ≠ p := by
    intro hrp
    have hrdivp : r ∣ p := by rw [hrp]
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop hrd hrdivp)
  letI : Fact r.Prime := ⟨hr⟩
  let P : Nat.Primes := ⟨r, hr⟩
  let vr : HeightOneSpectrum ℤ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P
  let v : RationalAwayFromPPlaces p :=
    ⟨vr, prime_place_ne_fixed p r hp hr hrnep⟩
  have hv := (RationalAwayFromPIntegralSet.mem_iff
    (algebraMap ℚ (RationalAwayFromPAdeleRing p hp) q)).mp hq v
  have hv' : (vr.valuation ℚ) q ≤ 1 := by
    rw [show
      (algebraMap ℚ (RationalAwayFromPAdeleRing p hp) q) v =
        algebraMap ℚ (vr.adicCompletion ℚ) q by rfl] at hv
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hv
    rw [HeightOneSpectrum.algebraMap_adicCompletion] at hv
    simp only [Function.comp_apply, Algebra.algebraMap_self_apply] at hv
    -- Mathlib v4.31: the completion coercion now goes through `WithVal.equiv`.
    first
      | simpa only [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using! hv
      | (rw [Valued.valuedCompletion_apply] at hv; exact hv)
      | exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := vr) q) ▸ hv
      | exact (Valued.valuedCompletion_apply _).symm ▸ hv
  have hr' : Rat.padicValuation r q ≤ 1 := by
    have he := Rat.HeightOneSpectrum.valuation_equiv_padicValuation vr
    have h := he.le_one_iff_le_one.mp hv'
    simpa [vr, P] using! h
  exact ((Rat.padicValuation_le_one_iff).mp hr') hrd

theorem int_dvd_of_awayFromPIntegralMultiple_algebraMap
    (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : N ≠ 0)
    (hNp : N.Coprime p) (z : ℤ)
    (hz : awayFromPIntegralMultiple p hp N
      (algebraMap ℚ (RationalAwayFromPAdeleRing p hp) (z : ℚ))) :
    (N : ℤ) ∣ z := by
  rcases hz with ⟨a, ha, hza⟩
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hquot :
      algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
          ((z : ℚ) / (N : ℚ)) = a := by
    calc
      algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
          ((z : ℚ) / (N : ℚ)) =
          algebraMap ℚ (RationalAwayFromPAdeleRing p hp) (z : ℚ) *
            algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((N : ℚ)⁻¹) := by
        rw [div_eq_mul_inv, map_mul]
      _ = ((N : RationalAwayFromPAdeleRing p hp) * a) *
            algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((N : ℚ)⁻¹) := by
        rw [hza]
      _ = a := by
        rw [show (N : RationalAwayFromPAdeleRing p hp) =
          algebraMap ℚ (RationalAwayFromPAdeleRing p hp) (N : ℚ) by simp]
        rw [mul_assoc, mul_comm a, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hNq, map_one, one_mul]
  let q : ℚ := (z : ℚ) / (N : ℚ)
  have hdenZ : (q.den : ℤ) ∣ (N : ℤ) := by
    dsimp only [q]
    rw [show (z : ℚ) / (N : ℚ) = Rat.divInt z (N : ℤ) by
      simpa using! Rat.intCast_div_eq_divInt z (N : ℤ)]
    exact Rat.den_dvd z N
  have hden : q.den ∣ N := Int.ofNat_dvd.mp hdenZ
  have hdenCop : q.den.Coprime p := Nat.Coprime.of_dvd_left hden hNp
  have hqint : q.isInt :=
    rational_mem_awayFromPIntegralSet_isInt_of_coprime_den p hp q (by
      rw [show algebraMap ℚ (RationalAwayFromPAdeleRing p hp) q = a by
        simpa [q] using! hquot]
      exact ha) hdenCop
  refine ⟨q.num, ?_⟩
  have hqeq : q = (q.num : ℚ) := Rat.eq_num_of_isInt hqint
  have hzq : (z : ℚ) = (N : ℚ) * (q.num : ℚ) := by
    dsimp only [q] at hqeq
    field_simp [hNq] at hqeq
    exact hqeq
  exact_mod_cast hzq

open StandardModularFullLevelReduction

noncomputable def rationalMatrixToAwayFromPAdeles
    (p : ℕ) (hp : p.Prime) :
    RationalMatrixGL2 →*
      GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp) :=
  Matrix.GeneralLinearGroup.map
    (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))

theorem rationalToAwayFromPAdeles_matrix
    (p : ℕ) (hp : p.Prime) (q : ModularCurveShimura.RationalGL2) :
    affineGroupPointsMulEquiv (Fin 2) ℚ
        (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp
          (ModularCurveShimura.rationalToFiniteAdeles q)) =
      rationalMatrixToAwayFromPAdeles p hp
        (affineGroupPointsMulEquiv (Fin 2) ℚ q) := by
  apply Units.ext
  ext i j
  rfl

theorem rational_mem_primeToP_principal_three_exists_integral
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (q : ModularCurveShimura.RationalGL2)
    (hq : ModularCurveShimura.rationalToFiniteAdeles q ∈
      generalLinearTwoPrimeToPAssembledPrincipalLevel p hp 3) :
    ∃ z : PrincipalLevelTorsion.IntGL2,
      integralMatrixToRationals z =
          affineGroupPointsMulEquiv (Fin 2) ℚ q ∧
        PrincipalLevelTorsion.IsPrincipalCongruent 3 z := by
  let qmat : RationalMatrixGL2 :=
    affineGroupPointsMulEquiv (Fin 2) ℚ q
  have hfull : ModularCurveShimura.rationalToFiniteAdeles q ∈
      generalLinearTwoFiniteAdeleIntegralLevel := hq.1
  have hqmatrix :
      rationalMatrixToFiniteAdeles qmat ∈
        generalLinearTwoMatrixIntegralSubgroup := by
    change affineGroupPointsMulEquiv (Fin 2) ℚ
      (ModularCurveShimura.rationalToFiniteAdeles q) ∈
        generalLinearTwoMatrixIntegralSubgroup at hfull
    rw [rationalToFiniteAdeles_matrix] at hfull
    exact hfull
  obtain ⟨z, hz⟩ :=
    (rationalMatrix_mem_integral_iff_exists_integral qmat).mp hqmatrix
  refine ⟨z, hz, ?_⟩
  intro i j
  have hawayPoint :
      generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp
          (ModularCurveShimura.rationalToFiniteAdeles q) ∈
        generalLinearTwoAwayFromPPrincipalLevel p hp 3 := hq.2
  change
    affineGroupPointsMulEquiv (Fin 2) ℚ
        (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp
          (ModularCurveShimura.rationalToFiniteAdeles q)) ∈
      generalLinearTwoAwayFromPMatrixPrincipalLevel p hp 3 at hawayPoint
  have haway : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp 3
    (affineGroupPointsMulEquiv (Fin 2) ℚ
      (generalLinearTwoFiniteAdeleAwayRestrictionPointHom p hp
        (ModularCurveShimura.rationalToFiniteAdeles q))) := hawayPoint.2
  rw [rationalToAwayFromPAdeles_matrix] at haway
  have hc := haway i j
  change awayFromPIntegralMultiple p hp 3
    (((rationalMatrixToAwayFromPAdeles p hp qmat :
        GeneralLinearTwoAwayFromPMatrixGroup (q := p) (hq := hp)) :
          Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) i j -
      if i = j then 1 else 0) at hc
  rw [← hz] at hc
  have hc' : awayFromPIntegralMultiple p hp 3
      (algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
        ((z i j - if i = j then 1 else 0 : ℤ) : ℚ)) := by
    simpa [rationalMatrixToAwayFromPAdeles, integralMatrixToRationals,
      map_sub] using hc
  exact int_dvd_of_awayFromPIntegralMultiple_algebraMap p hp 3 (by decide)
    (three_coprime_of_prime_five_le p hp hp5) _ hc'

theorem rational_primeToP_principal_three_torsion_free
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (q : ModularCurveShimura.RationalGL2)
    (hq : ModularCurveShimura.rationalToFiniteAdeles q ∈
      generalLinearTwoPrimeToPAssembledPrincipalLevel p hp 3)
    (m : ℕ) (hm : 0 < m) (hpow : q ^ m = 1) :
    q = 1 := by
  obtain ⟨z, hz, hzcong⟩ :=
    rational_mem_primeToP_principal_three_exists_integral p hp hp5 q hq
  have hqmatpow :
      (affineGroupPointsMulEquiv (Fin 2) ℚ q) ^ m = 1 := by
    simpa using! congrArg (affineGroupPointsMulEquiv (Fin 2) ℚ) hpow
  have hzpow : z ^ m = 1 := by
    apply PrincipalLevelTorsion.integralMatrixToRationals_injective
    rw [map_pow, hz, hqmatpow, map_one]
  have hzone :=
    PrincipalLevelTorsion.eq_one_of_principal_three_finite_order
      z hzcong m hm hzpow
  apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  rw [← hz, hzone, map_one]
  simp

theorem standardModularCoverPrimeToPLevelThree_isRationallyTorsionFree
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ModularCurveShimura.IsRationallyTorsionFreeLevel
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup := by
  intro q hq m hm hpow
  exact rational_primeToP_principal_three_torsion_free
    p hp hp5 q hq m hm hpow

end VasiuICM
