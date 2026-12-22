import RequestProject.Vasiu.StandardModularGL2FiniteAdeleLevel
import RequestProject.Vasiu.ModularCurveComplexUniformization
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleLevel
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# The rational stabilizer of the full modular finite-adelic level

This module proves the intersection half of the full-level adelic reduction.
A rational number integral at every finite place is an integer.  Entrywise,
this identifies the rational points of `GL2` whose finite-adelic image belongs
to the standard integral level with the image of the actual group `GL2(Z)`.

The remaining surjectivity half is strong approximation:
`GL2(A_f) = GL2(Q) GL2(Z-hat)`.
-/

namespace VasiuICM.StandardModularFullLevelReduction

open IsDedekindDomain
open Filter Topology
open scoped BigOperators

/-- A rational number is integral at every finite place exactly when it is an
integer. -/
theorem rational_mem_finiteAdeleIntegralSet_iff_isInt (q : ℚ) :
    algebraMap ℚ RationalFiniteAdeleRing q ∈ rationalFiniteAdeleIntegralSet ↔
      q.isInt := by
  constructor
  · intro hq
    rw [Rat.isInt, Nat.beq_eq_true_eq]
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hpd
    letI : Fact p.Prime := ⟨hp⟩
    let P : Nat.Primes := ⟨p, hp⟩
    let v : HeightOneSpectrum ℤ :=
      (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P
    have hv := (mem_rationalFiniteAdeleIntegralRange_iff
      (algebraMap ℚ RationalFiniteAdeleRing q)).mp hq v
    have hv' : (v.valuation ℚ) q ≤ 1 := by
      rw [show
        (algebraMap ℚ RationalFiniteAdeleRing q) v =
          algebraMap ℚ (v.adicCompletion ℚ) q by rfl] at hv
      rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hv
      rw [HeightOneSpectrum.algebraMap_adicCompletion] at hv
      simp only [Function.comp_apply, Algebra.algebraMap_self_apply] at hv
      simpa only [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using! hv
    have hp' : Rat.padicValuation p q ≤ 1 := by
      have he := Rat.HeightOneSpectrum.valuation_equiv_padicValuation v
      have h := he.le_one_iff_le_one.mp hv'
      simpa [v, P] using! h
    exact ((Rat.padicValuation_le_one_iff).mp hp') hpd
  · intro hq
    rw [Rat.eq_num_of_isInt hq]
    rw [show rationalFiniteAdeleIntegralSet =
      Set.range rationalFiniteAdeleIntegralMap by rfl]
    rw [mem_rationalFiniteAdeleIntegralRange_iff]
    intro v
    rw [show
      (algebraMap ℚ RationalFiniteAdeleRing (q.num : ℚ)) v =
        algebraMap ℚ (v.adicCompletion ℚ) (q.num : ℚ) by rfl]
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    rw [HeightOneSpectrum.algebraMap_adicCompletion]
    simp only [Function.comp_apply, Algebra.algebraMap_self_apply]
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact HeightOneSpectrum.valuation_le_one v q.num

abbrev RationalMatrixGL2 := Matrix.GeneralLinearGroup (Fin 2) ℚ

abbrev FiniteAdeleMatrixGL2 :=
  Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleRing

abbrev IntegralMatrixGL2 := Matrix.GeneralLinearGroup (Fin 2) ℤ

/-- Entrywise scalar extension from rational to finite-adelic matrices. -/
noncomputable def rationalMatrixToFiniteAdeles :
    RationalMatrixGL2 →* FiniteAdeleMatrixGL2 :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ RationalFiniteAdeleRing)

/-- Entrywise scalar extension from integral to rational matrices. -/
def integralMatrixToRationals : IntegralMatrixGL2 →* RationalMatrixGL2 :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)

/-- If a rational invertible matrix and its inverse have integer entries, the
matrix comes from an actual unit in the integral matrix ring. -/
theorem exists_integralMatrixGL2_of_isInt
    (g : RationalMatrixGL2)
    (hg : ∀ i j : Fin 2, (g i j).isInt)
    (hginv : ∀ i j : Fin 2, (g⁻¹ i j).isInt) :
    ∃ z : IntegralMatrixGL2, integralMatrixToRationals z = g := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (g i j).num
  let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (g⁻¹ i j).num
  have hA : A.map (Int.castRingHom ℚ) =
      (g : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    exact (Rat.eq_num_of_isInt (hg i j)).symm
  have hB : B.map (Int.castRingHom ℚ) =
      (g⁻¹ : RationalMatrixGL2).val := by
    ext i j
    dsimp only [B, Matrix.map_apply, Int.coe_castRingHom]
    exact (Rat.eq_num_of_isInt (hginv i j)).symm
  have hAB : A * B = 1 := by
    apply Matrix.map_injective (m := Fin 2) (n := Fin 2)
      (f := Int.castRingHom ℚ) Int.cast_injective
    calc
      (A * B).map (Int.castRingHom ℚ) =
          A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) :=
        Matrix.map_mul
      _ = g.val * (g⁻¹ : RationalMatrixGL2).val := by rw [hA, hB]
      _ = g.val * g.inv := rfl
      _ = 1 := g.val_inv
      _ = (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) := by
        ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hBA : B * A = 1 := by
    apply Matrix.map_injective (m := Fin 2) (n := Fin 2)
      (f := Int.castRingHom ℚ) Int.cast_injective
    calc
      (B * A).map (Int.castRingHom ℚ) =
          B.map (Int.castRingHom ℚ) * A.map (Int.castRingHom ℚ) :=
        Matrix.map_mul
      _ = (g⁻¹ : RationalMatrixGL2).val * g.val := by rw [hA, hB]
      _ = g.inv * g.val := rfl
      _ = 1 := g.inv_val
      _ = (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) := by
        ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
  let z : IntegralMatrixGL2 :=
    { val := A
      inv := B
      val_inv := hAB
      inv_val := hBA }
  refine ⟨z, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  exact congrFun (congrFun hA i) j

/-- Matrix form of the rational/integral intersection theorem. -/
theorem rationalMatrix_mem_integral_iff_exists_integral
    (g : RationalMatrixGL2) :
    generalLinearTwoMatrixIntegral (rationalMatrixToFiniteAdeles g) ↔
      ∃ z : IntegralMatrixGL2, integralMatrixToRationals z = g := by
  constructor
  · intro hg
    apply exists_integralMatrixGL2_of_isInt g
    · intro i j
      apply (rational_mem_finiteAdeleIntegralSet_iff_isInt (g i j)).mp
      simpa [rationalMatrixToFiniteAdeles] using! hg.1 i j
    · intro i j
      apply (rational_mem_finiteAdeleIntegralSet_iff_isInt (g⁻¹ i j)).mp
      have h := hg.2 i j
      have hmap : (rationalMatrixToFiniteAdeles g)⁻¹ =
          rationalMatrixToFiniteAdeles (g⁻¹) :=
        (map_inv rationalMatrixToFiniteAdeles g).symm
      rw [hmap] at h
      simpa only [rationalMatrixToFiniteAdeles,
        Matrix.GeneralLinearGroup.map_apply] using h
  · rintro ⟨z, rfl⟩
    constructor
    · intro i j
      apply (rational_mem_finiteAdeleIntegralSet_iff_isInt
        (integralMatrixToRationals z i j)).mpr
      change (((z i j : ℤ) : ℚ).isInt)
      rw [Rat.isInt, Nat.beq_eq_true_eq, Rat.den_intCast]
    · intro i j
      apply (rational_mem_finiteAdeleIntegralSet_iff_isInt
        ((integralMatrixToRationals z)⁻¹ i j)).mpr
      have hmap : (integralMatrixToRationals z)⁻¹ =
          integralMatrixToRationals (z⁻¹) :=
        (map_inv integralMatrixToRationals z).symm
      rw [hmap]
      change ((((z⁻¹) i j : ℤ) : ℚ).isInt)
      rw [Rat.isInt, Nat.beq_eq_true_eq, Rat.den_intCast]

/-- The represented diagonal map agrees with entrywise scalar extension under
the fixed matrix realizations. -/
theorem rationalToFiniteAdeles_matrix
    (g : ModularCurveShimura.RationalGL2) :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (ModularCurveShimura.rationalToFiniteAdeles g) =
      rationalMatrixToFiniteAdeles
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

/-- The stabilizer of the standard full finite-adelic level inside rational
`GL2` is exactly the image of `GL2(Z)`. -/
theorem rationalToFiniteAdeles_mem_standardLevel_iff_exists_integral
    (g : ModularCurveShimura.RationalGL2) :
    ModularCurveShimura.rationalToFiniteAdeles g ∈
        standardModularCoverFiniteAdelicLevel.subgroup ↔
      ∃ z : IntegralMatrixGL2,
        integralMatrixToRationals z =
          GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g := by
  change generalLinearTwoMatrixIntegral
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (ModularCurveShimura.rationalToFiniteAdeles g)) ↔ _
  rw [rationalToFiniteAdeles_matrix]
  exact rationalMatrix_mem_integral_iff_exists_integral _

/-! ## Common denominators in the finite adeles -/

noncomputable def finiteAdeleNonintegralSupport
    (x : RationalFiniteAdeleRing) : Set (HeightOneSpectrum ℤ) :=
  {v | x v ∉ v.adicCompletionIntegers ℚ}

theorem finiteAdeleNonintegralSupport_finite
    (x : RationalFiniteAdeleRing) :
    (finiteAdeleNonintegralSupport x).Finite := by
  exact Filter.eventually_cofinite.mp x.2

noncomputable def finiteAdeleNonintegralPlaces
    (x : RationalFiniteAdeleRing) : Finset (HeightOneSpectrum ℤ) :=
  (finiteAdeleNonintegralSupport_finite x).toFinset

theorem mem_finiteAdeleNonintegralPlaces_iff
    (x : RationalFiniteAdeleRing) (v : HeightOneSpectrum ℤ) :
    v ∈ finiteAdeleNonintegralPlaces x ↔
      x v ∉ v.adicCompletionIntegers ℚ := by
  simp [finiteAdeleNonintegralPlaces, finiteAdeleNonintegralSupport]

noncomputable def localClearingFactor
    (x : RationalFiniteAdeleRing) (v : HeightOneSpectrum ℤ) : ℤ :=
  Classical.choose
    (HeightOneSpectrum.adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers
      (R := ℤ) (K := ℚ) v (x v))

theorem localClearingFactor_mem_nonZeroDivisors
    (x : RationalFiniteAdeleRing) (v : HeightOneSpectrum ℤ) :
    localClearingFactor x v ∈ nonZeroDivisors ℤ :=
  (Classical.choose_spec
    (HeightOneSpectrum.adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers
      (R := ℤ) (K := ℚ) v (x v))).1

theorem localClearingFactor_ne_zero
    (x : RationalFiniteAdeleRing) (v : HeightOneSpectrum ℤ) :
    localClearingFactor x v ≠ 0 :=
  nonZeroDivisors.ne_zero (localClearingFactor_mem_nonZeroDivisors x v)

theorem mul_localClearingFactor_mem
    (x : RationalFiniteAdeleRing) (v : HeightOneSpectrum ℤ) :
    x v * algebraMap ℤ (v.adicCompletion ℚ) (localClearingFactor x v) ∈
      v.adicCompletionIntegers ℚ := by
  simpa only [localClearingFactor] using!
    (Classical.choose_spec
      (HeightOneSpectrum.adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers
        (R := ℤ) (K := ℚ) v (x v))).2

noncomputable def globalClearingFactor (x : RationalFiniteAdeleRing) : ℤ :=
  Finset.prod (finiteAdeleNonintegralPlaces x) (localClearingFactor x)

theorem globalClearingFactor_ne_zero (x : RationalFiniteAdeleRing) :
    globalClearingFactor x ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun v _ =>
    localClearingFactor_ne_zero x v

theorem globalClearingFactor_mul_mem_integral
    (x : RationalFiniteAdeleRing) :
    algebraMap ℚ RationalFiniteAdeleRing (globalClearingFactor x : ℚ) * x ∈
      rationalFiniteAdeleIntegralSet := by
  classical
  rw [show rationalFiniteAdeleIntegralSet =
    Set.range rationalFiniteAdeleIntegralMap by rfl]
  rw [mem_rationalFiniteAdeleIntegralRange_iff]
  intro v
  change
    algebraMap ℚ (v.adicCompletion ℚ) (globalClearingFactor x : ℚ) * x v ∈
      v.adicCompletionIntegers ℚ
  rw [show
    ((globalClearingFactor x : ℤ) : ℚ) =
      algebraMap ℤ ℚ (globalClearingFactor x) by rfl]
  rw [← IsScalarTower.algebraMap_apply ℤ ℚ (v.adicCompletion ℚ)]
  by_cases hv : v ∈ finiteAdeleNonintegralPlaces x
  · let rest : ℤ := Finset.prod ((finiteAdeleNonintegralPlaces x).erase v)
      (localClearingFactor x)
    have hfactor :
        globalClearingFactor x = localClearingFactor x v * rest := by
      exact (Finset.mul_prod_erase (finiteAdeleNonintegralPlaces x)
        (localClearingFactor x) hv).symm
    have hrest : algebraMap ℤ (v.adicCompletion ℚ) rest ∈
        v.adicCompletionIntegers ℚ :=
      HeightOneSpectrum.coe_mem_adicCompletionIntegers (K := ℚ) v rest
    have hlocal := mul_localClearingFactor_mem x v
    rw [hfactor, map_mul]
    have hprod := (v.adicCompletionIntegers ℚ).mul_mem _ _ hlocal hrest
    convert hprod using 1 <;> ac_rfl
  · have hx : x v ∈ v.adicCompletionIntegers ℚ := by
      exact Classical.not_not.mp
        (mt (mem_finiteAdeleNonintegralPlaces_iff x v).mpr hv)
    have hglobal :
        algebraMap ℤ (v.adicCompletion ℚ) (globalClearingFactor x) ∈
          v.adicCompletionIntegers ℚ :=
      HeightOneSpectrum.coe_mem_adicCompletionIntegers
        (K := ℚ) v (globalClearingFactor x)
    exact (v.adicCompletionIntegers ℚ).mul_mem _ _ hglobal hx

theorem rationalFiniteAdeleIntegralSet_mul_mem
    {x y : RationalFiniteAdeleRing}
    (hx : x ∈ rationalFiniteAdeleIntegralSet)
    (hy : y ∈ rationalFiniteAdeleIntegralSet) :
    x * y ∈ rationalFiniteAdeleIntegralSet := by
  rw [show rationalFiniteAdeleIntegralSet =
    Set.range rationalFiniteAdeleIntegralMap by rfl]
  rw [mem_rationalFiniteAdeleIntegralRange_iff]
  intro v
  change x v * y v ∈ v.adicCompletionIntegers ℚ
  exact (v.adicCompletionIntegers ℚ).mul_mem _ _
    ((mem_rationalFiniteAdeleIntegralRange_iff _).mp hx v)
    ((mem_rationalFiniteAdeleIntegralRange_iff _).mp hy v)

/-- One integer denominator clears every entry of a finite-adelic matrix. -/
noncomputable def matrixClearingFactor
    (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) : ℤ :=
  Finset.univ.prod fun ij : Fin 2 × Fin 2 =>
    globalClearingFactor (M ij.1 ij.2)

theorem matrixClearingFactor_ne_zero
    (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) :
    matrixClearingFactor M ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun ij _ =>
    globalClearingFactor_ne_zero (M ij.1 ij.2)

theorem matrixClearingFactor_mul_entry_mem_integral
    (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)
    (i j : Fin 2) :
    algebraMap ℚ RationalFiniteAdeleRing (matrixClearingFactor M : ℚ) *
        M i j ∈ rationalFiniteAdeleIntegralSet := by
  classical
  let ij : Fin 2 × Fin 2 := (i, j)
  let rest : ℤ := Finset.prod (Finset.univ.erase ij) fun kl : Fin 2 × Fin 2 =>
    globalClearingFactor (M kl.1 kl.2)
  have hfactor :
      matrixClearingFactor M =
        globalClearingFactor (M i j) * rest := by
    exact (Finset.mul_prod_erase Finset.univ
      (fun kl : Fin 2 × Fin 2 => globalClearingFactor (M kl.1 kl.2))
      (Finset.mem_univ ij)).symm
  have hrest :
      algebraMap ℚ RationalFiniteAdeleRing (rest : ℚ) ∈
        rationalFiniteAdeleIntegralSet := by
    apply (rational_mem_finiteAdeleIntegralSet_iff_isInt (rest : ℚ)).mpr
    change (((rest : ℤ) : ℚ).isInt)
    rw [Rat.isInt, Nat.beq_eq_true_eq, Rat.den_intCast]
  have hentry := globalClearingFactor_mul_mem_integral (M i j)
  rw [hfactor, Int.cast_mul, map_mul]
  rw [show
    algebraMap ℚ RationalFiniteAdeleRing
          (globalClearingFactor (M i j) : ℚ) *
        algebraMap ℚ RationalFiniteAdeleRing (rest : ℚ) * M i j =
      (algebraMap ℚ RationalFiniteAdeleRing
          (globalClearingFactor (M i j) : ℚ) * M i j) *
        algebraMap ℚ RationalFiniteAdeleRing (rest : ℚ) by ac_rfl]
  exact rationalFiniteAdeleIntegralSet_mul_mem hentry hrest

/-- Simultaneous two-sided denominator bounds for a finite-adelic invertible
matrix. -/
theorem exists_two_sided_matrix_denominators (g : FiniteAdeleMatrixGL2) :
    ∃ n m : ℤ,
      n ≠ 0 ∧ m ≠ 0 ∧
      (∀ i j : Fin 2,
        algebraMap ℚ RationalFiniteAdeleRing (n : ℚ) * g i j ∈
          rationalFiniteAdeleIntegralSet) ∧
      (∀ i j : Fin 2,
        algebraMap ℚ RationalFiniteAdeleRing (m : ℚ) * g⁻¹ i j ∈
          rationalFiniteAdeleIntegralSet) := by
  refine ⟨matrixClearingFactor g.val,
    matrixClearingFactor (g⁻¹ : FiniteAdeleMatrixGL2).val,
    matrixClearingFactor_ne_zero g.val,
    matrixClearingFactor_ne_zero (g⁻¹ : FiniteAdeleMatrixGL2).val, ?_, ?_⟩
  · exact matrixClearingFactor_mul_entry_mem_integral g.val
  · exact matrixClearingFactor_mul_entry_mem_integral
      (g⁻¹ : FiniteAdeleMatrixGL2).val

/-! ## Weak approximation over the rational finite adeles -/

/-- A neighborhood of an integral local point contains an entire rational
integer residue class modulo a power of the corresponding prime. -/
theorem exists_integer_residue_class_subset
    (v : HeightOneSpectrum ℤ)
    (x : v.adicCompletionIntegers ℚ)
    {U : Set (v.adicCompletionIntegers ℚ)}
    (hU : U ∈ 𝓝 x) :
    ∃ n : ℕ, ∃ a : ℤ, ∀ z : ℤ,
      ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ^ n ∣ z - a →
        (z : v.adicCompletionIntegers ℚ) ∈ U := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  letI : Fact p.1.Prime := ⟨p.2⟩
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  let eA := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let e : v.adicCompletionIntegers ℚ ≃ₜ ℤ_[p.1] := eA.toHomeomorph
  have hUex : U ∈ 𝓝 (e.symm (e x)) := by
    have hex : e.symm (e x) = x := e.symm_apply_apply x
    rw [hex]
    exact hU
  have hU' : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds hUex
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU'
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p.1 hε
  let a : ℤ := PadicInt.appr (e x) n
  refine ⟨n, a, fun z hz => ?_⟩
  have hx : e x - (a : ℤ_[p.1]) ∈
      Ideal.span {((p.1 : ℤ_[p.1]) ^ n)} := by
    simpa only [a, Nat.cast_ofNat, Int.cast_natCast] using!
      PadicInt.appr_spec n (e x)
  have hz' : (p.1 ^ n : ℤ) ∣ z - a := by
    simpa only [p, a] using! hz
  have hz : (z : ℤ_[p.1]) - (a : ℤ_[p.1]) ∈
      Ideal.span {((p.1 : ℤ_[p.1]) ^ n)} := by
    rw [Ideal.mem_span_singleton]
    simpa only [Int.cast_sub] using!
      (PadicInt.pow_p_dvd_int_iff n (z - a)).mpr hz'
  have hdiff : (z : ℤ_[p.1]) - e x ∈
      Ideal.span {((p.1 : ℤ_[p.1]) ^ n)} := by
    have := (Ideal.span {((p.1 : ℤ_[p.1]) ^ n)}).sub_mem hz hx
    convert this using 1 <;> ring
  have hnorm : ‖(z : ℤ_[p.1]) - e x‖ ≤
      (p.1 : ℝ) ^ (-(n : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr hdiff
  have hlocal : (z : ℤ_[p.1]) ∈ Metric.ball (e x) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hnorm.trans_lt hn
  have hmem : e.symm (z : ℤ_[p.1]) ∈ U := hball hlocal
  have hez : e (z : v.adicCompletionIntegers ℚ) = (z : ℤ_[p.1]) := by
    simpa only [e, eA] using! (map_intCast eA z)
  rw [← hez] at hmem
  simpa using! hmem

noncomputable def finitePlacePrimeIdeal
    (v : HeightOneSpectrum ℤ) : Ideal ℤ :=
  Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ)}

theorem finitePlacePrimeIdeal_prime (v : HeightOneSpectrum ℤ) :
    Prime (finitePlacePrimeIdeal v) := by
  apply Ideal.prime_span_singleton_iff.mpr
  exact (Nat.prime_iff_prime_int.mp
    (Rat.HeightOneSpectrum.primesEquiv v).2)

theorem finitePlacePrimeIdeal_injective :
    Function.Injective finitePlacePrimeIdeal := by
  intro v w hvw
  have hassoc : Associated
      (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ))
      (((Rat.HeightOneSpectrum.primesEquiv w : ℕ) : ℤ)) :=
    Ideal.span_singleton_eq_span_singleton.mp hvw
  have hp : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) =
      (Rat.HeightOneSpectrum.primesEquiv w : ℕ) := by
    have habs := Int.associated_iff_natAbs.mp hassoc
    simpa using! habs
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hp)

noncomputable def integerIntegralProduct
    (z : ℤ) : RationalFiniteAdeleIntegralProduct :=
  fun v => (z : v.adicCompletionIntegers ℚ)

/-- Simultaneous CRT approximation makes the diagonal integers dense in the
product of all finite local integer rings. -/
theorem denseRange_integerIntegralProduct :
    DenseRange integerIntegralProduct := by
  rw [show DenseRange integerIntegralProduct =
    Dense (Set.range integerIntegralProduct) by rfl]
  rw [dense_iff_inter_open]
  intro U hU
  rintro ⟨x, hxU⟩
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hxU
  rw [nhds_pi, Filter.mem_pi'] at hUx
  obtain ⟨I, t, ht, hsub⟩ := hUx
  choose n a ha using fun v =>
    exists_integer_residue_class_subset v (x v) (ht v)
  obtain ⟨z, hz⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := I) finitePlacePrimeIdeal n
    (fun v _ => finitePlacePrimeIdeal_prime v)
    (fun v _ w _ hvw => fun h => hvw (finitePlacePrimeIdeal_injective h))
    (fun v : I => a v.1)
  have hzU : integerIntegralProduct z ∈ U := by
    apply hsub
    intro v hv
    apply ha v z
    have hzv := hz v hv
    rw [finitePlacePrimeIdeal, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hzv
    simpa only [integerIntegralProduct] using! hzv
  exact ⟨integerIntegralProduct z, hzU, z, rfl⟩

theorem rationalFiniteAdeleIntegralMap_integerIntegralProduct (z : ℤ) :
    rationalFiniteAdeleIntegralMap (integerIntegralProduct z) =
      algebraMap ℚ RationalFiniteAdeleRing (z : ℚ) := by
  apply IsDedekindDomain.FiniteAdeleRing.ext
  intro v
  change ((z : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
    algebraMap ℚ (v.adicCompletion ℚ) (z : ℚ)
  calc
    ((z : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
        (z : v.adicCompletion ℚ) := by
      exact map_intCast (v.adicCompletionIntegers ℚ).subtype z
    _ = algebraMap ℚ (v.adicCompletion ℚ) (z : ℚ) := by
      rw [show (z : v.adicCompletion ℚ) =
        algebraMap ℤ (v.adicCompletion ℚ) z by
          exact (map_intCast (algebraMap ℤ (v.adicCompletion ℚ)) z).symm]
      rw [IsScalarTower.algebraMap_apply ℤ ℚ (v.adicCompletion ℚ)]
      rfl

/-- Finite-adele weak approximation for `Q`. -/
theorem denseRange_rationalFiniteAdele_algebraMap :
    DenseRange (algebraMap ℚ RationalFiniteAdeleRing) := by
  rw [show DenseRange (algebraMap ℚ RationalFiniteAdeleRing) =
    Dense (Set.range (algebraMap ℚ RationalFiniteAdeleRing)) by rfl]
  rw [dense_iff_inter_open]
  intro U hU
  rintro ⟨x, hxU⟩
  let d : ℤ := globalClearingFactor x
  have hd : d ≠ 0 := globalClearingFactor_ne_zero x
  have hy : algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) * x ∈
      rationalFiniteAdeleIntegralSet :=
    globalClearingFactor_mul_mem_integral x
  change algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) * x ∈
    Set.range rationalFiniteAdeleIntegralMap at hy
  obtain ⟨y, hy⟩ := hy
  let f : RationalFiniteAdeleIntegralProduct → RationalFiniteAdeleRing :=
    fun a => algebraMap ℚ RationalFiniteAdeleRing ((d : ℚ)⁻¹) *
      rationalFiniteAdeleIntegralMap a
  have hf : Continuous f :=
    continuous_const.mul rationalFiniteAdeleIntegralMap_isOpenEmbedding.continuous
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hfy : f y = x := by
    dsimp only [f]
    rw [hy]
    calc
      algebraMap ℚ RationalFiniteAdeleRing ((d : ℚ)⁻¹) *
          (algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) * x) =
        (algebraMap ℚ RationalFiniteAdeleRing ((d : ℚ)⁻¹) *
          algebraMap ℚ RationalFiniteAdeleRing (d : ℚ)) * x := by
            rw [mul_assoc]
      _ = x := by rw [← map_mul, inv_mul_cancel₀ hdq, map_one, one_mul]
  have hpreOpen : IsOpen (f ⁻¹' U) := hU.preimage hf
  have hpreNonempty : (f ⁻¹' U).Nonempty := by
    refine ⟨y, ?_⟩
    simpa only [Set.mem_preimage, hfy] using! hxU
  obtain ⟨a, haRange, haU⟩ :=
    (show Dense (Set.range integerIntegralProduct) from
      denseRange_integerIntegralProduct).exists_mem_open hpreOpen hpreNonempty
  obtain ⟨z, rfl⟩ := haRange
  refine ⟨f (integerIntegralProduct z), haU, ?_⟩
  refine ⟨((d : ℚ)⁻¹ * (z : ℚ)), ?_⟩
  dsimp only [f]
  rw [rationalFiniteAdeleIntegralMap_integerIntegralProduct, map_mul]

end VasiuICM.StandardModularFullLevelReduction
