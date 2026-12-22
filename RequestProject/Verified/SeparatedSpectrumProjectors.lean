import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

/-!
# Integral projectors for a unit-separated spectrum

This file formalizes the integral spectral-projector argument used in the
sentence following the root-subgroup construction in Proposition
`prop:lie-recovery`, §3.2 of `Vasiu_integral_models_streamlined.tex`: distinct
weights whose differences are units yield integral Lagrange idempotents and a
direct-sum weight decomposition.
-/

namespace VasiuICM

open scoped BigOperators

universe uR uM uI

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {ι : Type uI} [Fintype ι] [DecidableEq ι]

/-- **Inverse weight difference used in Proposition `prop:lie-recovery`, §3.2.** -/
noncomputable def separatedSpectrumInverse
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j)) (i j : ι) : R :=
  if h : i = j then 0 else ↑((pairwiseUnit i j h).unit⁻¹)

/-- **Lagrange polynomial for one separated weight in Proposition
`prop:lie-recovery`, §3.2.**  Every denominator is inverted through its unit
witness, so this polynomial is integral over the base ring. -/
noncomputable def separatedSpectrumPolynomial
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j)) (i : ι) :
    Polynomial R :=
  ∏ j ∈ Finset.univ.erase i,
    Polynomial.C (separatedSpectrumInverse weights pairwiseUnit i j) *
      (Polynomial.X - Polynomial.C (weights j))

/-- **Split annihilating polynomial in the weight-projector sentence of
Proposition `prop:lie-recovery`, §3.2.** -/
noncomputable def splitSpectrumPolynomial (weights : ι → R) : Polynomial R :=
  ∏ i, (Polynomial.X - Polynomial.C (weights i))

/-- **Evaluation of scalar polynomials at the Cartan operator in Proposition
`prop:lie-recovery`, §3.2.** -/
def polynomialAtEnd (H : Module.End R M) (f : Polynomial R) : Module.End R M :=
  Polynomial.eval₂ (algebraMap R (Module.End R M)) H f

/-- **Polynomial evaluation homomorphism for the spectral-projector argument in
Proposition `prop:lie-recovery`, §3.2.**  This packages evaluation at the Cartan
operator as a ring homomorphism. -/
def polynomialAtEndHom (H : Module.End R M) :
    Polynomial R →+* Module.End R M :=
  Polynomial.eval₂RingHom' (algebraMap R (Module.End R M)) H
    (fun r => Algebra.commutes r H)

/-- **Cancellation of an inverse weight difference in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem separatedSpectrumInverse_mul_sub
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    {i j : ι} (hij : i ≠ j) :
    separatedSpectrumInverse weights pairwiseUnit i j * (weights i - weights j) = 1 := by
  simp [separatedSpectrumInverse, hij]

/-- **Reverse cancellation of an inverse weight difference in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem sub_mul_separatedSpectrumInverse
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    {i j : ι} (hij : i ≠ j) :
    (weights i - weights j) * separatedSpectrumInverse weights pairwiseUnit i j = 1 := by
  simpa [mul_comm] using!
    separatedSpectrumInverse_mul_sub weights pairwiseUnit hij

/-- **Self-evaluation of a Lagrange polynomial in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem separatedSpectrumPolynomial_eval_self
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j)) (i : ι) :
    (separatedSpectrumPolynomial weights pairwiseUnit i).eval (weights i) = 1 := by
  simp [separatedSpectrumPolynomial, Polynomial.eval_prod, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub]
  apply Finset.prod_eq_one
  intro j hj
  exact separatedSpectrumInverse_mul_sub weights pairwiseUnit (Finset.mem_erase.mp hj).1.symm

/-- **Off-diagonal evaluation of a Lagrange polynomial in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem separatedSpectrumPolynomial_eval_other
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    {i j : ι} (hij : i ≠ j) :
    (separatedSpectrumPolynomial weights pairwiseUnit i).eval (weights j) = 0 := by
  simp [separatedSpectrumPolynomial, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  simp

/-- **Unit-separated root divisibility principle used for the Lagrange
identities in Proposition `prop:lie-recovery`, §3.2.**  Pairwise-unit
separation is used when successively removing the monic linear factors. -/
theorem unitSeparated_prod_X_sub_C_dvd
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    (s : Finset ι) (f : Polynomial R)
    (hroots : ∀ i ∈ s, f.eval (weights i) = 0) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (weights i))) ∣ f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha_root : f.eval (weights a) = 0 := hroots a (Finset.mem_insert_self a s)
    have has_factor : (Polynomial.X - Polynomial.C (weights a)) ∣ f := by
      rw [Polynomial.dvd_iff_isRoot]
      exact ha_root
    have hs : ∀ i ∈ s, f.eval (weights i) = 0 :=
      fun i his => hroots i (Finset.mem_insert_of_mem his)
    have ih_applied := ih hs
    rw [Finset.prod_insert has]
    have hcoprime : IsCoprime (Polynomial.X - Polynomial.C (weights a))
        (∏ x ∈ s, (Polynomial.X - Polynomial.C (weights x))) := by
      apply IsCoprime.prod_right
      intro x hx
      have hax : a ≠ x := fun h => has (h ▸ hx)
      have hunit : IsUnit (weights x - weights a) := pairwiseUnit x a hax.symm
      have : IsUnit (Polynomial.C (weights x - weights a)) := Polynomial.isUnit_C.mpr hunit
      have hdiff : (Polynomial.X - Polynomial.C (weights a)) -
          (Polynomial.X - Polynomial.C (weights x)) =
          Polynomial.C (weights x - weights a) := by simp [Polynomial.C_sub]
      rw [IsCoprime]
      obtain ⟨u, hu⟩ := this
      refine ⟨↑u⁻¹, -↑u⁻¹, ?_⟩
      calc
        ↑u⁻¹ * (Polynomial.X - Polynomial.C (weights a)) +
            (-↑u⁻¹) * (Polynomial.X - Polynomial.C (weights x)) =
            ↑u⁻¹ * ((Polynomial.X - Polynomial.C (weights a)) -
              (Polynomial.X - Polynomial.C (weights x))) := by ring
        _ = ↑u⁻¹ * Polynomial.C (weights x - weights a) := by rw [hdiff]
        _ = ↑u⁻¹ * ↑u := by rw [hu]
        _ = 1 := u.inv_mul
    exact hcoprime.mul_dvd has_factor ih_applied

/-- **Distinct Lagrange polynomials have product divisible by the split
spectrum polynomial in Proposition `prop:lie-recovery`, §3.2.** -/
theorem splitSpectrumPolynomial_dvd_lagrange_mul
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    {i j : ι} (hij : i ≠ j) :
    splitSpectrumPolynomial weights ∣
      separatedSpectrumPolynomial weights pairwiseUnit i *
        separatedSpectrumPolynomial weights pairwiseUnit j := by
  apply unitSeparated_prod_X_sub_C_dvd weights pairwiseUnit Finset.univ _
  intro k _
  rw [Polynomial.eval_mul]
  rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj
  · exact absurd rfl hij
  · rw [(separatedSpectrumPolynomial_eval_other weights pairwiseUnit (Ne.symm hij))]
    ring
  · rw [(separatedSpectrumPolynomial_eval_other weights pairwiseUnit hij)]
    ring
  · rw [(separatedSpectrumPolynomial_eval_other weights pairwiseUnit hki.symm)]
    ring

/-- **The Lagrange partition-of-unity error is divisible by the split
spectrum polynomial in Proposition `prop:lie-recovery`, §3.2.** -/
theorem splitSpectrumPolynomial_dvd_sum_lagrange_sub_one
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j)) :
    splitSpectrumPolynomial weights ∣
      (∑ i, separatedSpectrumPolynomial weights pairwiseUnit i) - 1 := by
  apply unitSeparated_prod_X_sub_C_dvd weights pairwiseUnit Finset.univ
  intro k _
  have hsum : ∑ i, (separatedSpectrumPolynomial weights pairwiseUnit i).eval (weights k) = 1 := by
    have h1 : ∀ i ∈ Finset.univ, i ≠ k →
        (separatedSpectrumPolynomial weights pairwiseUnit i).eval (weights k) = 0 :=
      fun i _ hik => separatedSpectrumPolynomial_eval_other weights pairwiseUnit hik
    have h2 : k ∉ Finset.univ →
        (separatedSpectrumPolynomial weights pairwiseUnit k).eval (weights k) = 0 :=
      fun hk => by simp at hk
    rw [Finset.sum_eq_single k
      (f := fun i => (separatedSpectrumPolynomial weights pairwiseUnit i).eval (weights k)) h1 h2]
    exact separatedSpectrumPolynomial_eval_self weights pairwiseUnit k
  rw [Polynomial.eval_sub, Polynomial.eval_finset_sum, hsum]
  simp

/-- **The idempotence error of a Lagrange polynomial is divisible by the split
spectrum polynomial in Proposition `prop:lie-recovery`, §3.2.** -/
theorem splitSpectrumPolynomial_dvd_lagrange_sq_sub
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j)) (i : ι) :
    splitSpectrumPolynomial weights ∣
      separatedSpectrumPolynomial weights pairwiseUnit i ^ 2 -
        separatedSpectrumPolynomial weights pairwiseUnit i := by
  apply unitSeparated_prod_X_sub_C_dvd weights pairwiseUnit Finset.univ _
  intro j _
  simp [Polynomial.eval_sub, Polynomial.eval_pow]
  rcases eq_or_ne j i with rfl | hji
  · rw [separatedSpectrumPolynomial_eval_self weights pairwiseUnit]
    ring
  · rw [separatedSpectrumPolynomial_eval_other weights pairwiseUnit hji.symm]
    ring

/-- **The weight-relation polynomial is divisible by the split spectrum
polynomial in Proposition `prop:lie-recovery`, §3.2.** -/
theorem splitSpectrumPolynomial_dvd_X_sub_C_mul_lagrange
    (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j)) (i : ι) :
    splitSpectrumPolynomial weights ∣
      (Polynomial.X - Polynomial.C (weights i)) *
        separatedSpectrumPolynomial weights pairwiseUnit i := by
  unfold separatedSpectrumPolynomial splitSpectrumPolynomial
  use ∏ j ∈ Finset.univ.erase i, Polynomial.C (separatedSpectrumInverse weights pairwiseUnit i j)
  rw [Finset.prod_mul_distrib]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  ring

/-- **Lagrange spectral projector in Proposition `prop:lie-recovery`, §3.2.** -/
noncomputable def separatedSpectrumProjector
    (H : Module.End R M) (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j)) (i : ι) :
    Module.End R M :=
  polynomialAtEnd H (separatedSpectrumPolynomial weights pairwiseUnit i)

/-- **Orthogonality of distinct Lagrange projectors in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem separatedSpectrum_projector_mul_projector
    (H : Module.End R M) (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    (annihilates : polynomialAtEnd H (splitSpectrumPolynomial weights) = 0)
    {i j : ι} (hij : i ≠ j) :
    separatedSpectrumProjector H weights pairwiseUnit i *
      separatedSpectrumProjector H weights pairwiseUnit j = 0 := by
  unfold separatedSpectrumProjector
  have h1 : polynomialAtEnd H (separatedSpectrumPolynomial weights pairwiseUnit i) *
      polynomialAtEnd H (separatedSpectrumPolynomial weights pairwiseUnit j) =
      polynomialAtEndHom H
        (separatedSpectrumPolynomial weights pairwiseUnit i *
          separatedSpectrumPolynomial weights pairwiseUnit j) := by
    exact (RingHom.map_mul (polynomialAtEndHom H) _ _).symm
  rw [h1]
  obtain ⟨q, hq⟩ := splitSpectrumPolynomial_dvd_lagrange_mul weights pairwiseUnit hij
  rw [hq]
  simp only [map_mul]
  have h2 : polynomialAtEndHom H (splitSpectrumPolynomial weights) = 0 := annihilates
  rw [h2, zero_mul]

/-- **The sum of Lagrange projectors is the identity in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem separatedSpectrum_sum_projectors
    (H : Module.End R M) (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    (annihilates : polynomialAtEnd H (splitSpectrumPolynomial weights) = 0) :
    ∑ i, separatedSpectrumProjector H weights pairwiseUnit i = 1 := by
  -- The sum of Lagrange polynomials minus 1 is divisible by the split spectrum polynomial
  have hdvd := splitSpectrumPolynomial_dvd_sum_lagrange_sub_one weights pairwiseUnit
  -- So there exists q such that (∑ P_i) - 1 = splitSpectrumPolynomial * q
  obtain ⟨q, hq⟩ := hdvd
  -- Evaluating at H, the RHS becomes 0 because splitSpectrumPolynomial annihilates H
  have h_eval_eq : ∀ f : Polynomial R, polynomialAtEnd H f = polynomialAtEndHom H f := fun f => rfl
  -- First, let's work with the ring homomorphism
  have h_eval' : polynomialAtEndHom H ((∑ i, separatedSpectrumPolynomial weights pairwiseUnit i) - 1) =
      polynomialAtEndHom H (splitSpectrumPolynomial weights * q) := by rw [hq]
  rw [RingHom.map_mul] at h_eval'
  -- Now convert back to polynomialAtEnd
  simp only [← h_eval_eq] at h_eval'
  rw [annihilates, MulZeroClass.zero_mul] at h_eval'
  -- h_eval' : polynomialAtEnd H (∑ P_i - 1) = 0
  -- Now unfold polynomialAtEnd to use Polynomial.eval₂ lemmas
  simp only [polynomialAtEnd] at h_eval'
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_one] at h_eval'
  -- h_eval' : polynomialAtEnd H (∑ P_i) - 1 = 0
  -- So polynomialAtEnd H (∑ P_i) = 1
  have h_sum : polynomialAtEnd H (∑ i, separatedSpectrumPolynomial weights pairwiseUnit i) = 1 := by
    simp only [polynomialAtEnd]
    exact eq_of_sub_eq_zero h_eval'
  -- The sum of evaluations equals evaluation of sum (ring homomorphism property)
  convert h_sum using 1
  unfold separatedSpectrumProjector polynomialAtEnd
  -- Use that eval₂RingHom' is a ring homomorphism, so it commutes with sums
  have h_comm : (∑ i, Polynomial.eval₂ (algebraMap R (Module.End R M)) H (separatedSpectrumPolynomial weights pairwiseUnit i)) =
      Polynomial.eval₂ (algebraMap R (Module.End R M)) H (∑ i, separatedSpectrumPolynomial weights pairwiseUnit i) := by
    have hHom : ∀ p : Polynomial R, Polynomial.eval₂ (algebraMap R (Module.End R M)) H p = polynomialAtEndHom H p := fun p => rfl
    simp only [hHom]
    rw [map_sum]
  rw [h_comm]

/-- **Idempotence of each separated-spectrum projector in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem separatedSpectrum_projector_sq
    (H : Module.End R M) (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    (annihilates : polynomialAtEnd H (splitSpectrumPolynomial weights) = 0) (i : ι) :
    separatedSpectrumProjector H weights pairwiseUnit i ^ 2 =
      separatedSpectrumProjector H weights pairwiseUnit i := by
  have sum_eq : ∑ j, separatedSpectrumProjector H weights pairwiseUnit j = 1 :=
    separatedSpectrum_sum_projectors H weights pairwiseUnit annihilates
  have h : separatedSpectrumProjector H weights pairwiseUnit i =
      separatedSpectrumProjector H weights pairwiseUnit i * separatedSpectrumProjector H weights pairwiseUnit i := by
    calc separatedSpectrumProjector H weights pairwiseUnit i
        = 1 * separatedSpectrumProjector H weights pairwiseUnit i := by rw [one_mul]
      _ = (∑ j, separatedSpectrumProjector H weights pairwiseUnit j) *
          separatedSpectrumProjector H weights pairwiseUnit i := by rw [sum_eq]
      _ = ∑ j, separatedSpectrumProjector H weights pairwiseUnit j *
          separatedSpectrumProjector H weights pairwiseUnit i := by rw [Finset.sum_mul]
      _ = separatedSpectrumProjector H weights pairwiseUnit i *
          separatedSpectrumProjector H weights pairwiseUnit i +
          ∑ j ∈ Finset.univ.erase i, separatedSpectrumProjector H weights pairwiseUnit j *
          separatedSpectrumProjector H weights pairwiseUnit i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      _ = separatedSpectrumProjector H weights pairwiseUnit i *
          separatedSpectrumProjector H weights pairwiseUnit i + 0 := by
          congr 1
          apply Finset.sum_eq_zero
          intro j hj
          exact separatedSpectrum_projector_mul_projector H weights pairwiseUnit annihilates
            (Finset.mem_erase.mp hj).1
      _ = separatedSpectrumProjector H weights pairwiseUnit i *
          separatedSpectrumProjector H weights pairwiseUnit i := by rw [add_zero]
  rw [sq, h.symm]

/-- **Spectral relation for each projector in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem separatedSpectrum_H_mul_projector
    (H : Module.End R M) (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    (annihilates : polynomialAtEnd H (splitSpectrumPolynomial weights) = 0) (i : ι) :
    H * separatedSpectrumProjector H weights pairwiseUnit i =
      (weights i • LinearMap.id) * separatedSpectrumProjector H weights pairwiseUnit i := by
  -- Key: (X - weights i) * P_i = splitSpectrumPolynomial weights * Q for some Q
  -- Because P_i = ∏_{j ≠ i} C(unit inverse) * (X - weights j), so (X - weights i) * P_i has all factors
  have hdiv : (Polynomial.X - Polynomial.C (weights i)) * separatedSpectrumPolynomial weights pairwiseUnit i =
    splitSpectrumPolynomial weights * (∏ j ∈ Finset.univ.erase i, Polynomial.C (separatedSpectrumInverse weights pairwiseUnit i j)) := by
    simp [separatedSpectrumPolynomial, splitSpectrumPolynomial]
    rw [Finset.prod_mul_distrib]
    rw [← mul_assoc]
    rw [mul_comm ((Polynomial.X - Polynomial.C (weights i)) * (∏ x ∈ Finset.univ.erase i, Polynomial.C _))]
    rw [← mul_assoc]
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  -- Evaluate hdiv at H:
  have heval : polynomialAtEnd H ((Polynomial.X - Polynomial.C (weights i)) * separatedSpectrumPolynomial weights pairwiseUnit i) = 0 := by
    rw [hdiv]
    simp only [polynomialAtEnd]
    simp
    rw [show polynomialAtEnd H (splitSpectrumPolynomial weights) = Polynomial.eval₂ (algebraMap R (Module.End R M)) H (splitSpectrumPolynomial weights) from rfl] at annihilates
    rw [annihilates]
    simp
  -- Now: heval says (H - weights i • id) * projector = 0
  simp only [polynomialAtEnd] at heval
  simp at heval
  -- heval : (H - weights i • id) * projector = 0
  have heq : H * separatedSpectrumProjector H weights pairwiseUnit i =
      (weights i • LinearMap.id) * separatedSpectrumProjector H weights pairwiseUnit i := by
    have : (algebraMap R (Module.End R M)) (weights i) = weights i • LinearMap.id := rfl
    rw [this] at heval
    simpa [mul_sub] using! eq_of_sub_eq_zero heval
  exact heq

/-- **Projector range defining the integral weight space in Proposition
`prop:lie-recovery`, §3.2.** -/
noncomputable def spectralSubmodule (H : Module.End R M) (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j)) (i : ι) :
    Submodule R M := LinearMap.range (separatedSpectrumProjector H weights pairwiseUnit i)

/-- **Canonical summation map from integral weight spaces in Proposition
`prop:lie-recovery`, §3.2.** -/
noncomputable def spectralSubmoduleSum (H : Module.End R M) (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j)) :
    ((i : ι) → spectralSubmodule H weights pairwiseUnit i) →ₗ[R] M where
  toFun x := ∑ i, (x i : M)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

/-- **Integral direct-sum spectral decomposition in Proposition
`prop:lie-recovery`, §3.2.** -/
noncomputable def separatedSpectrum_decomposition
    (H : Module.End R M) (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    (annihilates : polynomialAtEnd H (splitSpectrumPolynomial weights) = 0) :
    ((i : ι) → spectralSubmodule H weights pairwiseUnit i) ≃ₗ[R] M := by
  refine LinearEquiv.ofBijective (spectralSubmoduleSum H weights pairwiseUnit) ?_
  constructor
  · intro x y hxy
    ext j
    -- spectralSubmoduleSum x = spectralSubmoduleSum y means ∑ i, (x i : M) = ∑ i, (y i : M)
    simp only [spectralSubmoduleSum] at hxy
    have hsum : ∑ i, (x i : M) = ∑ i, (y i : M) := hxy
    -- Apply projector j to both sides
    have h1 : separatedSpectrumProjector H weights pairwiseUnit j (∑ i, (x i : M)) =
              separatedSpectrumProjector H weights pairwiseUnit j (∑ i, (y i : M)) := by
      rw [hsum]
    -- projector j is a linear map, so it distributes over the sum
    have h2 : ∑ i, separatedSpectrumProjector H weights pairwiseUnit j (x i : M) =
              ∑ i, separatedSpectrumProjector H weights pairwiseUnit j (y i : M) := by
      calc ∑ i, separatedSpectrumProjector H weights pairwiseUnit j (x i : M)
          = separatedSpectrumProjector H weights pairwiseUnit j (∑ i, (x i : M)) := by simp
        _ = separatedSpectrumProjector H weights pairwiseUnit j (∑ i, (y i : M)) := by rw [hsum]
        _ = ∑ i, separatedSpectrumProjector H weights pairwiseUnit j (y i : M) := by simp
    -- For i ≠ j, projector j (x i) = 0 by orthogonality
    -- For i = j, projector j (x j) = x j by idempotence (x j ∈ range)
    have h_proj_x : separatedSpectrumProjector H weights pairwiseUnit j (x j : M) = (x j : M) := by
      have := (x j).property
      obtain ⟨p, hp⟩ := this
      rw [← hp]
      have hsq := separatedSpectrum_projector_sq H weights pairwiseUnit annihilates j
      rw [sq] at hsq
      have hsq' : ∀ m, (separatedSpectrumProjector H weights pairwiseUnit j * separatedSpectrumProjector H weights pairwiseUnit j) m = separatedSpectrumProjector H weights pairwiseUnit j m := by
        intro m; rw [hsq]
      exact hsq' p
    have h_proj_y : separatedSpectrumProjector H weights pairwiseUnit j (y j : M) = (y j : M) := by
      have := (y j).property
      obtain ⟨p, hp⟩ := this
      rw [← hp]
      have hsq := separatedSpectrum_projector_sq H weights pairwiseUnit annihilates j
      rw [sq] at hsq
      have hsq' : ∀ m, (separatedSpectrumProjector H weights pairwiseUnit j * separatedSpectrumProjector H weights pairwiseUnit j) m = separatedSpectrumProjector H weights pairwiseUnit j m := by
        intro m; rw [hsq]
      exact hsq' p
    -- Now use h2: the sum ∑ i, projector j (x i) = ∑ i, projector j (y i)
    -- For i ≠ j, projector j (x i) = 0 by orthogonality (x i ∈ range projector i)
    -- For i = j, projector j (x j) = x j
    have hxj : ∑ i, separatedSpectrumProjector H weights pairwiseUnit j (x i : M) = (x j : M) := by
      rw [Finset.sum_eq_single j]
      · exact h_proj_x
      · intro i _ hij
        have hij' : j ≠ i := hij.symm
        have horth := separatedSpectrum_projector_mul_projector H weights pairwiseUnit annihilates hij'
        have := (x i).property
        obtain ⟨p, hp⟩ := this
        rw [← hp]
        rw [show (separatedSpectrumProjector H weights pairwiseUnit j) ((separatedSpectrumProjector H weights pairwiseUnit i) p) =
              ((separatedSpectrumProjector H weights pairwiseUnit j) * (separatedSpectrumProjector H weights pairwiseUnit i)) p by rfl]
        rw [horth]
        simp
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    have hyj : ∑ i, separatedSpectrumProjector H weights pairwiseUnit j (y i : M) = (y j : M) := by
      rw [Finset.sum_eq_single j]
      · exact h_proj_y
      · intro i _ hij
        have hij' : j ≠ i := hij.symm
        have horth := separatedSpectrum_projector_mul_projector H weights pairwiseUnit annihilates hij'
        have := (y i).property
        obtain ⟨p, hp⟩ := this
        rw [← hp]
        rw [show (separatedSpectrumProjector H weights pairwiseUnit j) ((separatedSpectrumProjector H weights pairwiseUnit i) p) =
              ((separatedSpectrumProjector H weights pairwiseUnit j) * (separatedSpectrumProjector H weights pairwiseUnit i)) p by rfl]
        rw [horth]
        simp
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hxj, hyj] at h2
    exact h2
  · intro m
    use fun i => ⟨separatedSpectrumProjector H weights pairwiseUnit i m, ⟨m, rfl⟩⟩
    simp [spectralSubmoduleSum]
    rw [← Finset.sum_apply]
    have h := separatedSpectrum_sum_projectors H weights pairwiseUnit annihilates
    convert congrArg (· m) h using 1
    all_goals first | rfl | exact (show (1 : Module.End R M) m = m from rfl).symm | simp

/-- **The Cartan operator acts by its weight on each integral spectral
submodule in Proposition `prop:lie-recovery`, §3.2.** -/
theorem separatedSpectrum_acts_as_weight
    (H : Module.End R M) (weights : ι → R)
    (pairwiseUnit : ∀ i j, i ≠ j → IsUnit (weights i - weights j))
    (annihilates : polynomialAtEnd H (splitSpectrumPolynomial weights) = 0)
    (i : ι) (x : spectralSubmodule H weights pairwiseUnit i) :
    H x = weights i • (x : M) := by
  rw [spectralSubmodule] at x
  rename_i y
  have spectral := separatedSpectrum_H_mul_projector H weights pairwiseUnit annihilates i
  simp only [separatedSpectrumProjector] at spectral
  have h := y.property
  change (y : M) ∈ LinearMap.range (separatedSpectrumProjector H weights pairwiseUnit i) at h
  rw [LinearMap.mem_range] at h
  obtain ⟨w, hw⟩ := h
  rw [← hw]
  exact DFunLike.congr_fun spectral w

end VasiuICM

#print axioms VasiuICM.separatedSpectrum_projector_mul_projector
#print axioms VasiuICM.separatedSpectrum_sum_projectors
#print axioms VasiuICM.separatedSpectrum_projector_sq
#print axioms VasiuICM.separatedSpectrum_decomposition
#print axioms VasiuICM.separatedSpectrum_acts_as_weight
