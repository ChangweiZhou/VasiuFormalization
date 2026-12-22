import RequestProject.Vasiu.StandardModularFullLevelLattice

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

open IsDedekindDomain
open scoped BigOperators

namespace VasiuICM.StandardModularFullLevelReduction

/-! ## The prime-local saturation obstruction

The global lattice basis gives an integral finite-adelic matrix.  To prove
that its inverse is integral, the remaining argument must rule out a
non-unit local determinant.  The following is the exact residue-kernel step:
over `ℤ_[p]`, a non-unit determinant produces a nonzero residue vector whose
integer lift becomes divisible by `p` after applying the matrix. -/

theorem padic_matrix_nonunit_det_residue_kernel
    {p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (hdet : ¬ IsUnit A.det) :
    ∃ n : Fin 2 → ℕ,
      (∃ i, (n i : ZMod p) ≠ 0) ∧
      (∀ i, (Matrix.mulVec A (fun j => (n j : ℤ_[p]))) i ∈
        Ideal.span {(p : ℤ_[p])}) := by
  let Abar : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    PadicInt.toZMod.mapMatrix A
  have hdetbar : Abar.det = 0 := by
    have hdetmax : A.det ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [IsLocalRing.mem_maximalIdeal]
      exact hdet
    have hdetker : PadicInt.toZMod A.det = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact hdetmax
    rw [show Abar.det = PadicInt.toZMod A.det by
      dsimp [Abar]
      rw [RingHom.map_det]
      apply congrArg Matrix.det
      ext i j
      rfl]
    exact hdetker
  obtain ⟨y, hy, hy0⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (A := ZMod p) (M := Abar)).mpr hdetbar
  let n : Fin 2 → ℕ := fun i => (y i).val
  refine ⟨n, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := not_forall.mp (by
      intro h
      apply hy
      funext i
      exact (ZMod.natCast_zmod_val (y i)).symm.trans (h i))
    exact ⟨i, by simpa [n] using! hi⟩
  · intro i
    rw [Ideal.mem_span_singleton]
    apply PadicInt.zmodRepr_eq_zero_iff_dvd.mp
    change ((Matrix.mulVec A (fun j => (n j : ℤ_[p]))) i).zmodRepr = 0
    have hmap := congr_fun hy0 i
    simp only [Pi.zero_apply] at hmap
    change (Matrix.mulVec Abar y) i = 0 at hmap
    have hn (j : Fin 2) : PadicInt.toZMod (n j : ℤ_[p]) = y j := by
      dsimp [n, PadicInt.toZMod, PadicInt.toZModHom]
      rw [PadicInt.zmodRepr_natCast_of_lt (ZMod.val_lt (y j))]
      exact ZMod.natCast_zmod_val (y j)
    have hmapring : PadicInt.toZMod
        ((Matrix.mulVec A (fun j => (n j : ℤ_[p]))) i) = 0 := by
      rw [RingHom.map_mulVec]
      have hfun : (PadicInt.toZMod : ℤ_[p] → ZMod p) ∘
          (fun j => (n j : ℤ_[p])) = y := by
        funext j
        exact hn j
      rw [hfun]
      simpa only [Abar] using! hmap
    rw [← PadicInt.val_toZMod_eq_zmodRepr]
    simpa using! congrArg ZMod.val hmapring

lemma matrix_mulVec_div_by_of_mulVec_eq_mul
    {K : Type} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (p c : K) (n : Fin 2 → K)
    (i : Fin 2) (hp : p ≠ 0)
    (h : (Matrix.mulVec A n) i = p * c) :
    (Matrix.mulVec A (fun j => n j / p)) i = c := by
  rw [Matrix.mulVec, dotProduct]
  calc
    (∑ j : Fin 2, A i j * (n j / p)) =
        (∑ j : Fin 2, A i j * n j) * p⁻¹ := by
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (p * c) * p⁻¹ := by
      have hi : (∑ j : Fin 2, A i j * n j) = p * c := by
        simpa only [Matrix.mulVec, dotProduct] using! h
      rw [hi]
    _ = c := by
      calc
        (p * c) * p⁻¹ = c * (p * p⁻¹) := by ring
        _ = c := by rw [mul_inv_cancel₀ hp, mul_one]

/-! ## The divided residue vector away from the distinguished prime

The residue-kernel obstruction is local at one prime.  Away from that prime,
the corresponding rational denominator is a unit in the local integer ring.
These two lemmas record the exact completion calculation needed to transport
the obstruction back to the global rational lattice. -/

theorem rationalPrimeInverse_mem_adicCompletionIntegers_of_ne
    (P : Nat.Primes) (v : HeightOneSpectrum ℤ)
    (hv : Rat.HeightOneSpectrum.primesEquiv v ≠ P) :
    ((algebraMap ℚ (v.adicCompletion ℚ)) ((P.1 : ℚ)⁻¹)) ∈
      v.adicCompletionIntegers ℚ := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self_apply]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  let r : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  letI : Fact r.1.Prime := ⟨r.2⟩
  have he := Rat.HeightOneSpectrum.valuation_equiv_padicValuation v
  apply he.le_one_iff_le_one.mpr
  rw [Rat.padicValuation_le_one_iff]
  intro hd
  have hd' : r.1 ∣ P.1 := by
    simpa [Rat.inv_natCast_den, P.2.ne_zero] using! hd
  have hEq : r.1 = P.1 :=
    (Nat.prime_dvd_prime_iff_eq r.2 P.2).mp hd'
  exact hv (Subtype.ext hEq)

theorem integralMatrix_mulVec_div_prime_mem_at_ne
    (P : Nat.Primes)
    (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)
    (hM : ∀ i j, M i j ∈ rationalFiniteAdeleIntegralSet)
    (n : Fin 2 → ℕ) (v : HeightOneSpectrum ℤ)
    (hv : Rat.HeightOneSpectrum.primesEquiv v ≠ P) :
    ∀ i, (Matrix.mulVec M
      (fun j => algebraMap ℚ RationalFiniteAdeleRing
        ((n j : ℚ) / (P.1 : ℚ)))) i v ∈
      v.adicCompletionIntegers ℚ := by
  intro i
  rw [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_two]
  apply (v.adicCompletionIntegers ℚ).add_mem _ _
  · apply (v.adicCompletionIntegers ℚ).mul_mem _ _
    · exact (VasiuICM.RationalFiniteAdeleIntegralSet.mem_iff (M i 0)).mp
        (hM i 0) v
    · change (algebraMap ℚ (v.adicCompletion ℚ)
        ((n 0 : ℚ) / (P.1 : ℚ))) ∈ v.adicCompletionIntegers ℚ
      rw [map_div₀]
      apply (v.adicCompletionIntegers ℚ).mul_mem _ _
      · simpa only [HeightOneSpectrum.algebraMap_adicCompletion,
          Function.comp_apply, Algebra.algebraMap_self_apply] using!
          (HeightOneSpectrum.coe_mem_adicCompletionIntegers
            (K := ℚ) v (n 0))
      · simpa only [map_inv₀] using!
          rationalPrimeInverse_mem_adicCompletionIntegers_of_ne P v hv
  · apply (v.adicCompletionIntegers ℚ).mul_mem _ _
    · exact (VasiuICM.RationalFiniteAdeleIntegralSet.mem_iff (M i 1)).mp
        (hM i 1) v
    · change (algebraMap ℚ (v.adicCompletion ℚ)
        ((n 1 : ℚ) / (P.1 : ℚ))) ∈ v.adicCompletionIntegers ℚ
      rw [map_div₀]
      apply (v.adicCompletionIntegers ℚ).mul_mem _ _
      · simpa only [HeightOneSpectrum.algebraMap_adicCompletion,
          Function.comp_apply, Algebra.algebraMap_self_apply] using!
          (HeightOneSpectrum.coe_mem_adicCompletionIntegers
            (K := ℚ) v (n 1))
      · simpa only [map_inv₀] using!
          rationalPrimeInverse_mem_adicCompletionIntegers_of_ne P v hv

section Prime

variable (P : Nat.Primes)
local instance : Fact P.1.Prime := ⟨P.2⟩

/-! The local residue relation can be transported through the actual
completion equivalence.  This is the distinguished-prime counterpart of
`integralMatrix_mulVec_div_prime_mem_at_ne`; the matrix in the conclusion is
the genuine finite-adelic left factor attached to the rational lattice basis. -/

private theorem integralMatrix_mulVec_div_prime_mem_at_of_residueKernel
    (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)
    (A : Matrix (Fin 2) (Fin 2) ℤ_[P.1])
    (hcompat : ∀ i j,
      Padic.adicCompletionEquiv ℤ P (A i j) =
        M i j ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P))
    (n : Fin 2 → ℕ)
    (hres : ∀ i, (Matrix.mulVec A (fun j => (n j : ℤ_[P.1])) i) ∈
      Ideal.span {(P.1 : ℤ_[P.1])}) :
    ∀ i, (Matrix.mulVec M
      (fun j => algebraMap ℚ RationalFiniteAdeleRing
        ((n j : ℚ) / (P.1 : ℚ)))) i
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P) ∈
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletionIntegers ℚ := by
  let v : HeightOneSpectrum ℤ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P
  let e : ℚ_[P.1] ≃A[ℚ] v.adicCompletion ℚ :=
    Padic.adicCompletionEquiv ℤ P
  have hp : (P.1 : ℚ_[P.1]) ≠ 0 := by
    exact_mod_cast P.2.ne_zero
  intro i
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hres i)
  have hcQ :
      ((Matrix.mulVec A (fun j => (n j : ℤ_[P.1])) i : ℤ_[P.1]) : ℚ_[P.1]) =
        (P.1 : ℚ_[P.1]) * (c : ℚ_[P.1]) := by
    exact congrArg (fun z : ℤ_[P.1] => (z : ℚ_[P.1])) hc
  have hcQ' :
      (Matrix.mulVec (A.map (algebraMap ℤ_[P.1] ℚ_[P.1]))
        (fun j => (n j : ℚ_[P.1])) i) =
        (P.1 : ℚ_[P.1]) * (c : ℚ_[P.1]) := by
    have hmap := RingHom.map_mulVec (algebraMap ℤ_[P.1] ℚ_[P.1]) A
      (fun j => (n j : ℤ_[P.1])) i
    calc
      _ = algebraMap ℤ_[P.1] ℚ_[P.1]
          (Matrix.mulVec A (fun j => (n j : ℤ_[P.1])) i) := by
        simpa only [Function.comp_apply, map_natCast] using! hmap.symm
      _ = _ := hcQ
  have hdiv := matrix_mulVec_div_by_of_mulVec_eq_mul
    (A.map (algebraMap ℤ_[P.1] ℚ_[P.1]))
    (P.1 : ℚ_[P.1]) (c : ℚ_[P.1])
    (fun j => (n j : ℚ_[P.1])) i hp hcQ'
  have hdiv' := congrArg e hdiv
  have hvec (j : Fin 2) :
      algebraMap ℚ (v.adicCompletion ℚ)
          ((n j : ℚ) / (P.1 : ℚ)) =
        e ((n j : ℚ_[P.1]) / (P.1 : ℚ_[P.1])) := by
    have heq (x : ℚ_[P.1]) : e.toAlgEquiv x = e x :=
      congrFun (ContinuousAlgEquiv.coe_toAlgEquiv e) x
    have hcomm (r : ℚ) :
        algebraMap ℚ (v.adicCompletion ℚ) r =
          e (algebraMap ℚ ℚ_[P.1] r) := by
      calc
        _ = e.toAlgEquiv (algebraMap ℚ ℚ_[P.1] r) := by
          exact (e.commutes r).symm
        _ = _ := heq _
    calc
      algebraMap ℚ (v.adicCompletion ℚ)
          ((n j : ℚ) / (P.1 : ℚ)) =
          algebraMap ℚ (v.adicCompletion ℚ) (n j : ℚ) /
            algebraMap ℚ (v.adicCompletion ℚ) (P.1 : ℚ) := by
              rw [map_div₀]
      _ = e (algebraMap ℚ ℚ_[P.1] (n j : ℚ)) /
            e (algebraMap ℚ ℚ_[P.1] (P.1 : ℚ)) := by
              rw [hcomm, hcomm]
      _ = e.toAlgEquiv (algebraMap ℚ ℚ_[P.1] (n j : ℚ)) /
            e.toAlgEquiv (algebraMap ℚ ℚ_[P.1] (P.1 : ℚ)) := by
              rw [heq, heq]
      _ = e.toAlgEquiv ((algebraMap ℚ ℚ_[P.1] (n j : ℚ)) /
            (algebraMap ℚ ℚ_[P.1] (P.1 : ℚ))) := by
              rw [map_div₀]
      _ = e ((n j : ℚ_[P.1]) / (P.1 : ℚ_[P.1])) := by
              rw [heq]
              rfl
  have htarget :
      (Matrix.mulVec M
        (fun j => algebraMap ℚ RationalFiniteAdeleRing
          ((n j : ℚ) / (P.1 : ℚ)))) i v =
        e (Matrix.mulVec (A.map (algebraMap ℤ_[P.1] ℚ_[P.1]))
          (fun j => (n j : ℚ_[P.1]) / (P.1 : ℚ_[P.1])) i) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change
      M i 0 v * algebraMap ℚ (v.adicCompletion ℚ)
          ((n 0 : ℚ) / (P.1 : ℚ)) +
        M i 1 v * algebraMap ℚ (v.adicCompletion ℚ)
          ((n 1 : ℚ) / (P.1 : ℚ)) =
        e ((A.map (algebraMap ℤ_[P.1] ℚ_[P.1])) i 0 *
            ((n 0 : ℚ_[P.1]) / (P.1 : ℚ_[P.1])) +
          (A.map (algebraMap ℤ_[P.1] ℚ_[P.1])) i 1 *
            ((n 1 : ℚ_[P.1]) / (P.1 : ℚ_[P.1])))
    rw [hvec 0, hvec 1]
    simp only [Matrix.map_apply]
    rw [map_add, map_mul, map_mul]
    have hcompat0 := hcompat i 0
    have hcompat1 := hcompat i 1
    change e ((algebraMap ℤ_[P.1] ℚ_[P.1]) (A i 0)) = M i 0 v at hcompat0
    change e ((algebraMap ℤ_[P.1] ℚ_[P.1]) (A i 1)) = M i 1 v at hcompat1
    rw [hcompat0, hcompat1]
  rw [htarget, hdiv']
  rw [← PadicInt.coe_adicCompletionIntegersEquiv_apply]
  exact (PadicInt.adicCompletionIntegersEquiv ℤ P c).property

noncomputable def rationalAdelicLatticeLeftFactorAt
    (g : FiniteAdeleMatrixGL2) :
    Matrix (Fin 2) (Fin 2) ℤ_[P.1] := fun i j => by
  let v : HeightOneSpectrum ℤ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) :=
    Ring.toIntAlgebra _
  let x : v.adicCompletionIntegers ℚ :=
    ⟨(rationalAdelicLatticeLeftFactor g) i j v,
      (RationalFiniteAdeleIntegralSet.mem_iff _).mp
        (rationalAdelicLatticeLeftFactor_entry_integral g i j) v⟩
  exact (PadicInt.adicCompletionIntegersEquiv ℤ P).symm x

theorem rationalAdelicLatticeLeftFactorAt_toAdic
    (g : FiniteAdeleMatrixGL2) (i j : Fin 2) :
    Padic.adicCompletionEquiv ℤ P
        (rationalAdelicLatticeLeftFactorAt P g i j) =
      (rationalAdelicLatticeLeftFactor g i j)
        ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P) := by
  let v : HeightOneSpectrum ℤ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) :=
    Ring.toIntAlgebra _
  rw [← PadicInt.coe_adicCompletionIntegersEquiv_apply]
  unfold rationalAdelicLatticeLeftFactorAt
  dsimp
  rw [(PadicInt.adicCompletionIntegersEquiv ℤ P).apply_symm_apply]

/-- The non-unit local determinant obstruction is attached to the actual
finite-adelic matrix `g⁻¹q` produced by the rational lattice basis. -/
theorem rationalAdelicLatticeLeftFactorAt_nonunit_det_residueKernel
    (g : FiniteAdeleMatrixGL2)
    (hdet : ¬ IsUnit (rationalAdelicLatticeLeftFactorAt P g).det) :
    ∃ n : Fin 2 → ℕ,
      (∃ i, (n i : ZMod P.1) ≠ 0) ∧
      (∀ i, (Matrix.mulVec (rationalAdelicLatticeLeftFactorAt P g)
          (fun j => (n j : ℤ_[P.1]))) i ∈
        Ideal.span {(P.1 : ℤ_[P.1])}) := by
  exact padic_matrix_nonunit_det_residue_kernel
    (rationalAdelicLatticeLeftFactorAt P g) hdet

theorem rationalAdelicLatticeLeftFactor_mulVec_div_prime_mem_at
    (g : FiniteAdeleMatrixGL2) (n : Fin 2 → ℕ)
    (hres : ∀ i, (Matrix.mulVec (rationalAdelicLatticeLeftFactorAt P g)
        (fun j => (n j : ℤ_[P.1])) i) ∈
      Ideal.span {(P.1 : ℤ_[P.1])}) :
    ∀ i, (Matrix.mulVec (rationalAdelicLatticeLeftFactor g)
      (fun j => algebraMap ℚ RationalFiniteAdeleRing
        ((n j : ℚ) / (P.1 : ℚ)))) i
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P) ∈
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletionIntegers ℚ := by
  exact integralMatrix_mulVec_div_prime_mem_at_of_residueKernel P
    (rationalAdelicLatticeLeftFactor g)
    (rationalAdelicLatticeLeftFactorAt P g)
    (fun i j => rationalAdelicLatticeLeftFactorAt_toAdic P g i j)
    n hres

theorem rationalAdelicLatticeLeftFactor_mulVec_div_prime_mem
    (g : FiniteAdeleMatrixGL2) (n : Fin 2 → ℕ)
    (hres : ∀ i, (Matrix.mulVec (rationalAdelicLatticeLeftFactorAt P g)
        (fun j => (n j : ℤ_[P.1])) i) ∈
      Ideal.span {(P.1 : ℤ_[P.1])}) :
    ∀ i, (Matrix.mulVec (rationalAdelicLatticeLeftFactor g)
      (fun j => algebraMap ℚ RationalFiniteAdeleRing
        ((n j : ℚ) / (P.1 : ℚ)))) i ∈
      rationalFiniteAdeleIntegralSet := by
  intro i
  rw [RationalFiniteAdeleIntegralSet.mem_iff]
  intro v
  let vP : HeightOneSpectrum ℤ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P
  by_cases hv : v = vP
  · subst v
    exact rationalAdelicLatticeLeftFactor_mulVec_div_prime_mem_at
      P g n hres i
  · apply integralMatrix_mulVec_div_prime_mem_at_ne P
      (rationalAdelicLatticeLeftFactor g)
      (fun i j => rationalAdelicLatticeLeftFactor_entry_integral g i j)
      n v
    intro heq
    apply hv
    apply (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).injective
    simpa [vP] using! heq

private theorem rationalVectorToFiniteAdeles_mulVec
    (Q : Matrix (Fin 2) (Fin 2) ℚ) (x : RationalVector) :
    rationalVectorToFiniteAdeles (Matrix.mulVec Q x) =
      Matrix.mulVec (Q.map (algebraMap ℚ RationalFiniteAdeleRing))
        (rationalVectorToFiniteAdeles x) := by
  funext i
  change algebraMap ℚ RationalFiniteAdeleRing
      ((Matrix.mulVec Q x) i) = _
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]
  rfl

private theorem rationalAdelicLattice_eq_span_qBasis
    (g : FiniteAdeleMatrixGL2) :
    rationalAdelicLattice g =
      Submodule.span ℤ (Set.range (rationalAdelicLatticeQBasis g)) := by
  apply le_antisymm
  · intro x hx
    have hsum := (rationalAdelicLatticeBasis g).sum_repr ⟨x, hx⟩
    change (⟨x, hx⟩ : rationalAdelicLattice g).val ∈
      Submodule.span ℤ (Set.range (rationalAdelicLatticeQBasis g))
    rw [← congrArg (fun z : rationalAdelicLattice g =>
      (z : RationalVector)) hsum]
    change (∑ j, ((rationalAdelicLatticeBasis g).repr ⟨x, hx⟩) j •
      (rationalAdelicLatticeBasis g j).val) ∈
      Submodule.span ℤ (Set.range (rationalAdelicLatticeQBasis g))
    apply Submodule.sum_mem
    intro j hj
    apply Submodule.smul_mem
      (Submodule.span ℤ (Set.range (rationalAdelicLatticeQBasis g)))
    apply Submodule.subset_span
    exact ⟨j, rationalAdelicLatticeQBasis_apply g j⟩
  · rw [Submodule.span_le]
    rintro x ⟨j, rfl⟩
    rw [rationalAdelicLatticeQBasis_apply]
    exact (rationalAdelicLatticeBasis g j).property

private theorem dividedNaturalVector_not_mem
    (n : Fin 2 → ℕ)
    (hn : ∃ i, (n i : ZMod P.1) ≠ 0) :
    (fun j => (n j : ℚ) / (P.1 : ℚ)) ∉ rationalIntegerVectorSubmodule := by
  intro hmem
  obtain ⟨i, hi⟩ := hn
  obtain ⟨z, hz⟩ := hmem i
  have hpq : (P.1 : ℚ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hmul : (n i : ℚ) = (P.1 : ℚ) * (z : ℚ) := by
    calc
      (n i : ℚ) = ((n i : ℚ) / (P.1 : ℚ)) * (P.1 : ℚ) := by
        field_simp
      _ = (z : ℚ) * (P.1 : ℚ) := by rw [hz]
      _ = (P.1 : ℚ) * (z : ℚ) := by ring
  have hmulZ : (n i : ℤ) = (P.1 : ℤ) * z := by
    exact_mod_cast hmul
  have hzero' : ((n i : ℤ) : ZMod P.1) = 0 := by
    rw [hmulZ, Int.cast_mul]
    simp
  have hzero : (n i : ZMod P.1) = 0 := by
    simpa only [Int.cast_natCast] using! hzero'
  exact hi hzero

private theorem rationalAdelicLattice_dividedBasisVector_mem
    (g : FiniteAdeleMatrixGL2) (n : Fin 2 → ℕ)
    (hInt : ∀ i, (Matrix.mulVec (rationalAdelicLatticeLeftFactor g)
      (fun j => algebraMap ℚ RationalFiniteAdeleRing
        ((n j : ℚ) / (P.1 : ℚ)))) i ∈
      rationalFiniteAdeleIntegralSet) :
    Matrix.mulVec (rationalAdelicLatticeBasisChange g :
      Matrix (Fin 2) (Fin 2) ℚ)
        (fun j => (n j : ℚ) / (P.1 : ℚ)) ∈
      rationalAdelicLattice g := by
  let y : RationalVector := fun j => (n j : ℚ) / (P.1 : ℚ)
  let x : RationalVector :=
    Matrix.mulVec (rationalAdelicLatticeBasisChange g :
      Matrix (Fin 2) (Fin 2) ℚ) y
  rw [rationalAdelicLattice_mem_iff]
  intro i
  have hvec := rationalVectorToFiniteAdeles_mulVec
    (rationalAdelicLatticeBasisChangeMatrix g) y
  have hmatrix :
      Matrix.mulVec (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)
          (rationalVectorToFiniteAdeles x) =
        Matrix.mulVec (rationalAdelicLatticeLeftFactor g)
          (rationalVectorToFiniteAdeles y) := by
    rw [show x = Matrix.mulVec (rationalAdelicLatticeBasisChangeMatrix g) y by
      rfl, hvec]
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [show x = Matrix.mulVec (rationalAdelicLatticeBasisChange g :
    Matrix (Fin 2) (Fin 2) ℚ) y by rfl] at hmatrix
  rw [hmatrix]
  have hSimpa := hInt i
  simp only [y, rationalVectorToFiniteAdeles, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
    LinearMap.lsmul_apply] at hSimpa ⊢
  exact hSimpa

private theorem rationalAdelicLatticeLeftFactorAt_nonunit_det_false
    (g : FiniteAdeleMatrixGL2)
    (hdet : ¬ IsUnit (rationalAdelicLatticeLeftFactorAt P g).det) : False := by
  obtain ⟨n, hn, hres⟩ :=
    rationalAdelicLatticeLeftFactorAt_nonunit_det_residueKernel P g hdet
  have hInt := rationalAdelicLatticeLeftFactor_mulVec_div_prime_mem
    P g n hres
  have hx := rationalAdelicLattice_dividedBasisVector_mem P g n hInt
  have hspan := rationalAdelicLattice_eq_span_qBasis g
  have hxspan :
      Matrix.mulVec (rationalAdelicLatticeBasisChange g :
        Matrix (Fin 2) (Fin 2) ℚ)
          (fun j => (n j : ℚ) / (P.1 : ℚ)) ∈
        Submodule.span ℤ (Set.range (rationalAdelicLatticeQBasis g)) := by
    rw [← hspan]
    exact hx
  have hrepr := (Module.Basis.mem_span_iff_repr_mem ℤ
    (rationalAdelicLatticeQBasis g)
    (Matrix.mulVec (rationalAdelicLatticeBasisChange g :
      Matrix (Fin 2) (Fin 2) ℚ)
        (fun j => (n j : ℚ) / (P.1 : ℚ)))).mp hxspan
  have hcoords :
      (rationalAdelicLatticeQBasis g).repr
          (Matrix.mulVec (rationalAdelicLatticeBasisChange g :
            Matrix (Fin 2) (Fin 2) ℚ)
              (fun j => (n j : ℚ) / (P.1 : ℚ))) =
        (fun j => (n j : ℚ) / (P.1 : ℚ)) := by
    have hsum :
        Matrix.mulVec (rationalAdelicLatticeBasisChange g :
          Matrix (Fin 2) (Fin 2) ℚ)
            (fun j => (n j : ℚ) / (P.1 : ℚ)) =
          ∑ j, ((n j : ℚ) / (P.1 : ℚ)) •
            rationalAdelicLatticeQBasis g j := by
      ext i
      rw [Matrix.mulVec, dotProduct]
      change (∑ j, (rationalAdelicLatticeBasisChange g) i j *
          ((n j : ℚ) / (P.1 : ℚ))) = _
      simp only [Finset.sum_apply, Pi.smul_apply]
      have hqij (j : Fin 2) :
          (rationalAdelicLatticeBasisChange g :
            Matrix (Fin 2) (Fin 2) ℚ) i j =
            (rationalAdelicLatticeQBasis g j) i := by
        exact rationalAdelicLatticeBasisChange_apply g i j
      simp_rw [hqij]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [smul_eq_mul]
      ring
    rw [hsum]
    ext i
    simp only [map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.single_apply]
    fin_cases i <;> simp
  have hmem :
      (fun j => (n j : ℚ) / (P.1 : ℚ)) ∈ rationalIntegerVectorSubmodule := by
    intro i
    obtain ⟨z, hz⟩ := hrepr i
    refine ⟨z, ?_⟩
    rw [← hcoords]
    exact hz
  exact dividedNaturalVector_not_mem P n hn hmem

theorem rationalAdelicLatticeLeftFactorAt_det_isUnit
    (g : FiniteAdeleMatrixGL2) :
    IsUnit (rationalAdelicLatticeLeftFactorAt P g).det := by
  by_contra hdet
  exact rationalAdelicLatticeLeftFactorAt_nonunit_det_false P g hdet

end Prime

/-! ## The integral adelic factor

The determinant-unit theorem is now used at its actual dependent indices to
construct the inverse of the rational-basis factor in the integral finite
adelic subgroup.  This closes the local inverse-integrality half of the
full-level strong-approximation reduction. -/

private theorem rationalAdelicLatticeMatrix_det_isUnit_of_GL2
    (g : FiniteAdeleMatrixGL2) :
    IsUnit ((g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).det) := by
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit g)

private theorem rationalAdelicLatticeMatrix_inv_det_isUnit_of_GL2
    (g : FiniteAdeleMatrixGL2) :
    IsUnit (((g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)⁻¹).det) := by
  exact Matrix.isUnit_nonsing_inv_det _
    (rationalAdelicLatticeMatrix_det_isUnit_of_GL2 g)

private theorem rationalAdelicLatticeLeftFactor_det_isUnit
    (g : FiniteAdeleMatrixGL2) :
    IsUnit (rationalAdelicLatticeLeftFactor g).det := by
  let q : RationalMatrixGL2 := rationalAdelicLatticeBasisChange g
  have hq :
      ((rationalMatrixToFiniteAdeles q : FiniteAdeleMatrixGL2) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) =
      (rationalAdelicLatticeBasisChangeMatrix g).map
        (algebraMap ℚ RationalFiniteAdeleRing) := by
    ext i j
    rfl
  have hfactor :
      rationalAdelicLatticeLeftFactor g =
        (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
          (rationalMatrixToFiniteAdeles q :
            Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) := by
    rw [rationalAdelicLatticeLeftFactor]
    rw [← hq]
  rw [hfactor, Matrix.det_mul]
  exact (rationalAdelicLatticeMatrix_inv_det_isUnit_of_GL2 g).mul
    (rationalAdelicLatticeMatrix_det_isUnit_of_GL2
      (rationalMatrixToFiniteAdeles q))

private theorem rationalAdelicLatticeGenericMapInv
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (L : Matrix.GeneralLinearGroup (Fin 2) R)
    (A : Matrix (Fin 2) (Fin 2) T)
    (f : R →+* S) (fA : T →+* S)
    (hA : IsUnit A.det)
    (hbase : (L : Matrix (Fin 2) (Fin 2) R).map f = A.map fA) :
    (((L⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R).map f) = (A⁻¹).map fA := by
  have hgroup := map_inv (Matrix.GeneralLinearGroup.map f) L
  have hmap :
      (((L⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R).map f) =
        ((L : Matrix (Fin 2) (Fin 2) R).map f)⁻¹ := by
    ext r s
    have hentry := congrArg (fun z : Matrix.GeneralLinearGroup (Fin 2) S =>
      (z : Matrix (Fin 2) (Fin 2) S) r s) hgroup
    have hSimpa := hentry
    simp only [Matrix.GeneralLinearGroup.map_apply,
      Matrix.GeneralLinearGroup.coe_inv, Matrix.map_apply] at hSimpa ⊢
    exact hSimpa
  rw [hmap, hbase]
  have hlocal : (A⁻¹).map fA * A.map fA = 1 := by
    rw [← Matrix.map_mul]
    rw [Matrix.nonsing_inv_mul A hA]
    ext r s
    simp [Matrix.map_apply, Matrix.one_apply]
  rw [Matrix.inv_eq_left_inv hlocal]

noncomputable def rationalAdelicLatticeLeftFactorGL2
    (g : FiniteAdeleMatrixGL2) : FiniteAdeleMatrixGL2 :=
  Matrix.GeneralLinearGroup.mk'' (rationalAdelicLatticeLeftFactor g)
    (rationalAdelicLatticeLeftFactor_det_isUnit g)

theorem rationalAdelicLatticeLeftFactorGL2_val
    (g : FiniteAdeleMatrixGL2) :
    (rationalAdelicLatticeLeftFactorGL2 g :
      Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) =
      rationalAdelicLatticeLeftFactor g := by
  rfl

section Adic

variable (P : Nat.Primes)
local instance : Fact P.1.Prime := ⟨P.2⟩

noncomputable def primeAdicCompletionEquiv (P : Nat.Primes) :
    ℚ_[P.1] ≃A[ℚ]
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletion ℚ := by
  letI : Fact P.1.Prime := ⟨P.2⟩
  exact Padic.adicCompletionEquiv ℤ P

noncomputable def primeAdicIntegralMap (P : Nat.Primes) :
    ℤ_[P.1] →+*
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletion ℚ := by
  letI : Fact P.1.Prime := ⟨P.2⟩
  let v : HeightOneSpectrum ℤ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (v.adicCompletionIntegers ℚ).subtype.comp
    (PadicInt.adicCompletionIntegersEquiv ℤ P).toRingEquiv.toRingHom

noncomputable def finiteAdeleEvalAt (P : Nat.Primes) :
    RationalFiniteAdeleRing →+*
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletion ℚ :=
  RestrictedProduct.evalRingHom
    (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P)

private theorem primeAdicIntegralMap_apply
    (P : Nat.Primes) (x : ℤ_[P.1]) :
    primeAdicIntegralMap P x =
      primeAdicCompletionEquiv P (x : ℚ_[P.1]) := by
  change ((PadicInt.adicCompletionIntegersEquiv ℤ P x :
    ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletionIntegers ℚ) :
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletion ℚ) =
    (Padic.adicCompletionEquiv ℤ P) (x : ℚ_[P.1])
  rw [PadicInt.coe_adicCompletionIntegersEquiv_apply]

private theorem rationalAdelicLatticeLeftFactor_eval_at_entry
    (P : Nat.Primes) (g : FiniteAdeleMatrixGL2) (i j : Fin 2) :
    finiteAdeleEvalAt P (rationalAdelicLatticeLeftFactor g i j) =
      primeAdicCompletionEquiv P
        ((rationalAdelicLatticeLeftFactorAt P g i j : ℤ_[P.1]) : ℚ_[P.1]) := by
  exact (rationalAdelicLatticeLeftFactorAt_toAdic P g i j).symm

private theorem matrix_map_eq_of_entrywise
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (M : Matrix (Fin 2) (Fin 2) R) (N : Matrix (Fin 2) (Fin 2) T)
    (f : R →+* S) (g : T →+* S)
    (h : ∀ i j, f (M i j) = g (N i j)) :
    M.map f = N.map g := by
  ext i j
  exact h i j

private theorem rationalAdelicLatticeLeftFactorGL2_eval_at
    (P : Nat.Primes) (g : FiniteAdeleMatrixGL2) :
    (rationalAdelicLatticeLeftFactorGL2 g :
      Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).map
        (finiteAdeleEvalAt P) =
      (rationalAdelicLatticeLeftFactorAt P g).map
        (primeAdicIntegralMap P) := by
  apply matrix_map_eq_of_entrywise
  intro r s
  change finiteAdeleEvalAt P (rationalAdelicLatticeLeftFactor g r s) =
    primeAdicIntegralMap P (rationalAdelicLatticeLeftFactorAt P g r s)
  rw [primeAdicIntegralMap_apply]
  exact rationalAdelicLatticeLeftFactor_eval_at_entry P g r s

private theorem rationalAdelicLatticeLeftFactorGL2_inv_map_at
    (P : Nat.Primes) (g : FiniteAdeleMatrixGL2) :
    ((((rationalAdelicLatticeLeftFactorGL2 g)⁻¹ : FiniteAdeleMatrixGL2) :
      Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).map
        (finiteAdeleEvalAt P)) =
      ((rationalAdelicLatticeLeftFactorAt P g)⁻¹).map
        (primeAdicIntegralMap P) := by
  letI : Fact P.1.Prime := ⟨P.2⟩
  have hA : IsUnit (rationalAdelicLatticeLeftFactorAt P g).det :=
    rationalAdelicLatticeLeftFactorAt_det_isUnit P g
  exact rationalAdelicLatticeGenericMapInv
    (rationalAdelicLatticeLeftFactorGL2 g)
    (rationalAdelicLatticeLeftFactorAt P g)
    (finiteAdeleEvalAt P) (primeAdicIntegralMap P) hA
    (rationalAdelicLatticeLeftFactorGL2_eval_at P g)

theorem rationalAdelicLatticeLeftFactorGL2_inv_entry_integral
    (P : Nat.Primes) (g : FiniteAdeleMatrixGL2)
    (i j : Fin 2) :
    (((rationalAdelicLatticeLeftFactorGL2 g)⁻¹ : FiniteAdeleMatrixGL2) :
      Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j
        ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P) ∈
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletionIntegers ℚ := by
  letI : Fact P.1.Prime := ⟨P.2⟩
  have hinv := rationalAdelicLatticeLeftFactorGL2_inv_map_at P g
  change finiteAdeleEvalAt P ((((rationalAdelicLatticeLeftFactorGL2 g)⁻¹ :
      FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2)
        RationalFiniteAdeleRing) i j) ∈
    ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletionIntegers ℚ
  have hinv_entry :
      finiteAdeleEvalAt P ((((rationalAdelicLatticeLeftFactorGL2 g)⁻¹ :
        FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2)
          RationalFiniteAdeleRing) i j) =
        primeAdicIntegralMap P ((rationalAdelicLatticeLeftFactorAt P g)⁻¹ i j) := by
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2)
        (((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletion ℚ) =>
      M i j) hinv
  rw [hinv_entry]
  change ((PadicInt.adicCompletionIntegersEquiv ℤ P
    ((rationalAdelicLatticeLeftFactorAt P g)⁻¹ i j) :
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletionIntegers ℚ) :
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm P).adicCompletion ℚ) ∈ _
  exact (PadicInt.adicCompletionIntegersEquiv ℤ P
    ((rationalAdelicLatticeLeftFactorAt P g)⁻¹ i j)).property

end Adic

noncomputable def rationalAdelicLatticeIntegralFactor
    (g : FiniteAdeleMatrixGL2) : FiniteAdeleMatrixGL2 :=
  (rationalAdelicLatticeLeftFactorGL2 g)⁻¹

theorem rationalAdelicLatticeIntegralFactor_integral
    (g : FiniteAdeleMatrixGL2) :
    generalLinearTwoMatrixIntegral (rationalAdelicLatticeIntegralFactor g) := by
  constructor
  · intro i j
    rw [RationalFiniteAdeleIntegralSet.mem_iff]
    intro v
    let P : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
    have hlocal := rationalAdelicLatticeLeftFactorGL2_inv_entry_integral P g i j
    change
      (((rationalAdelicLatticeLeftFactorGL2 g)⁻¹ : FiniteAdeleMatrixGL2) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j v ∈
        v.adicCompletionIntegers ℚ
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm_apply_apply v] at hlocal
    exact hlocal
  · intro i j
    change (rationalAdelicLatticeLeftFactorGL2 g : Matrix (Fin 2) (Fin 2)
      RationalFiniteAdeleRing) i j ∈ rationalFiniteAdeleIntegralSet
    change rationalAdelicLatticeLeftFactor g i j ∈
      rationalFiniteAdeleIntegralSet
    exact rationalAdelicLatticeLeftFactor_entry_integral g i j

private theorem rationalAdelicLatticeRationalMap_val
    (q : RationalMatrixGL2) :
    ((rationalMatrixToFiniteAdeles q : FiniteAdeleMatrixGL2) :
      Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) =
      q.map (algebraMap ℚ RationalFiniteAdeleRing) := by
  ext i j
  rfl

theorem rationalAdelicLatticeLeftFactorGL2_eq_product
    (g : FiniteAdeleMatrixGL2) :
    rationalAdelicLatticeLeftFactorGL2 g = g⁻¹ *
      rationalMatrixToFiniteAdeles (rationalAdelicLatticeBasisChange g) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change rationalAdelicLatticeLeftFactor g i j =
    ((g⁻¹ * rationalMatrixToFiniteAdeles
      (rationalAdelicLatticeBasisChange g) : FiniteAdeleMatrixGL2) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j
  rw [Matrix.GeneralLinearGroup.coe_mul]
  rw [Matrix.GeneralLinearGroup.coe_inv]
  rw [rationalAdelicLatticeLeftFactor]
  congr 1

theorem rationalAdelicLatticeLeftFactor_factorization
    (g : FiniteAdeleMatrixGL2) :
    rationalMatrixToFiniteAdeles (rationalAdelicLatticeBasisChange g) *
      rationalAdelicLatticeIntegralFactor g = g := by
  rw [rationalAdelicLatticeIntegralFactor,
    rationalAdelicLatticeLeftFactorGL2_eq_product]
  group

theorem exists_rationalMatrix_mul_integral
    (g : FiniteAdeleMatrixGL2) :
    ∃ q : RationalMatrixGL2, ∃ k : FiniteAdeleMatrixGL2,
      generalLinearTwoMatrixIntegral k ∧
        rationalMatrixToFiniteAdeles q * k = g := by
  exact ⟨rationalAdelicLatticeBasisChange g,
    rationalAdelicLatticeIntegralFactor g,
    rationalAdelicLatticeIntegralFactor_integral g,
    rationalAdelicLatticeLeftFactor_factorization g⟩

/-! ## The represented full-level factorization

The matrix factorization above is now transported back through the actual
represented `GL₂` point equivalence.  This is the exact group statement used
to normalize the finite-adelic coordinate in the modular complex quotient. -/

theorem exists_rationalGL2_mul_standardLevel
    (g : ModularCurveShimura.FiniteAdelicGL2) :
    ∃ q : ModularCurveShimura.RationalGL2,
      ∃ k : standardModularCoverFiniteAdelicLevel.subgroup,
        ModularCurveShimura.rationalToFiniteAdeles q * (k :
          ModularCurveShimura.FiniteAdelicGL2) = g := by
  let gm : FiniteAdeleMatrixGL2 :=
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g
  obtain ⟨qm, km, hkm, hfactor⟩ := exists_rationalMatrix_mul_integral gm
  let q : ModularCurveShimura.RationalGL2 :=
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm qm
  let k : ModularCurveShimura.FiniteAdelicGL2 :=
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm km
  have hk : k ∈ standardModularCoverFiniteAdelicLevel.subgroup := by
    change k ∈ generalLinearTwoFiniteAdeleIntegralLevel
    change generalLinearTwoMatrixIntegral
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ k)
    simpa [k] using! hkm
  refine ⟨q, ⟨k, hk⟩, ?_⟩
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv
    (Fin 2) ℚ).injective
  rw [map_mul]
  change
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      (ModularCurveShimura.rationalToFiniteAdeles q)) *
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ k) =
      GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g
  rw [rationalToFiniteAdeles_matrix]
  simpa [q, k, gm] using! hfactor

end VasiuICM.StandardModularFullLevelReduction
