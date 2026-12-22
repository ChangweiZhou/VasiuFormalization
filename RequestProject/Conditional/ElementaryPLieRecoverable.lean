import RequestProject.Verified.OneDimensionalTorusCharacters
import RequestProject.Verified.SeparatedSpectrumProjectors
import RequestProject.Verified.EndomorphismNilpotenceDescent

/-!
# Elementary p-Lie-recoverable torus representations in Vasiu AE.3

This file instantiates the integral separated-spectrum theorem from the actual
integer-character arithmetic and generic-fibre character decomposition in the
first step of Addenda and Errata §AE.3.  In particular, neither integral
projectors nor the integral annihilating polynomial are supplied as data.
-/

namespace VasiuICM

open scoped BigOperators TensorProduct

universe uR uK uM uI uB

variable {R : Type uR} [CommRing R] [IsLocalRing R]
variable {K : Type uK} [Field K] [Algebra R K]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {ι : Type uI} [Fintype ι] [DecidableEq ι]

/-- **Elementary `p`-Lie-recoverable input of AE.3, case i).**  This records
exactly the occurring integer characters, their pairwise noncongruence modulo
`p`, the integral Lie operator, and a generic-fibre eigenbasis realizing the
generic character decomposition.  It deliberately contains no integral
projectors, decomposition, unit-separation field, or annihilating relation. -/
structure ElementaryPLieRecoverableData (p : ℕ) (R : Type uR) (K : Type uK)
    (M : Type uM) (ι : Type uI) [CommRing R] [IsLocalRing R] [Field K]
    [Algebra R K] [AddCommGroup M] [Module R M] [Fintype ι] where
  weight : ι → ℤ
  weight_injective : Function.Injective weight
  weight_nondivisible : ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ weight i - weight j
  H : Module.End R M
  basisIndex : Type uB
  basisIndexFintype : Fintype basisIndex
  genericBasis : Module.Basis basisIndex K (K ⊗[R] M)
  basisWeight : basisIndex → ι
  weight_occurs : Function.Surjective basisWeight
  generic_action : ∀ b,
    LinearMap.baseChange K H (genericBasis b) =
      (weight (basisWeight b) : K) • genericBasis b

namespace ElementaryPLieRecoverableData

attribute [instance] basisIndexFintype

/-- **Integral Lie eigenvalue attached to an AE.3 character.** -/
def integralWeight (D : ElementaryPLieRecoverableData p R K M ι) (i : ι) : R :=
  torusCharacterDifferential R (D.weight i)

/-- **AE.3 nondivisibility gives pairwise-unit integral Lie eigenvalues.** -/
theorem elementary_pairwiseUnit (D : ElementaryPLieRecoverableData p R K M ι)
    [CharP (IsLocalRing.ResidueField R) p] :
    ∀ i j, i ≠ j → IsUnit ((D.weight i - D.weight j : ℤ) : R) := by
  intro i j hij
  exact isUnit_intCast_of_residueChar_not_dvd p (D.weight_nondivisible i j hij)

/-- **Pairwise-unit form for the integral scalar spectrum in AE.3.** -/
theorem elementary_integralWeight_pairwiseUnit
    (D : ElementaryPLieRecoverableData p R K M ι)
    [CharP (IsLocalRing.ResidueField R) p] :
    ∀ i j, i ≠ j → IsUnit (D.integralWeight i - D.integralWeight j) := by
  intro i j hij
  simpa [integralWeight, torusCharacterDifferential, ← Int.cast_sub] using!
    D.elementary_pairwiseUnit i j hij

/-- **Generic split-spectrum annihilation from the AE.3 character
 decomposition.**  The relation is derived by checking the generic eigenbasis,
not included in `ElementaryPLieRecoverableData`. -/
theorem elementary_generic_splitSpectrum_annihilates
    (D : ElementaryPLieRecoverableData p R K M ι) :
    polynomialAtEnd (LinearMap.baseChange K D.H)
      (splitSpectrumPolynomial (fun i => (D.weight i : K))) = 0 := by
  -- Use the eigenbasis to show annihilation
  apply D.genericBasis.ext
  intro b
  -- First, show that for the eigenvalue λ = weight(basisWeight b),
  -- polynomialAtEnd(T)(v) = polynomial.eval(λ) • v
  set lam : K := (D.weight (D.basisWeight b) : K)
  have h_eigen : LinearMap.baseChange K D.H (D.genericBasis b) = lam • D.genericBasis b :=
    D.generic_action b
  -- The polynomial evaluated at the eigenvalue is zero
  have h_eval_zero : (splitSpectrumPolynomial (fun i => (D.weight i : K))).eval lam = 0 := by
    unfold splitSpectrumPolynomial
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (D.basisWeight b))
    simp [lam]
  -- Key: f(T)(v) = f(λ) • v when T(v) = λ • v
  have h_poly_eigen : ∀ f : Polynomial K,
      polynomialAtEnd (LinearMap.baseChange K D.H) f (D.genericBasis b) =
      f.eval lam • D.genericBasis b := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp [polynomialAtEnd] at hp hq ⊢
      rw [hp, hq]
      simp [add_smul]
    | monomial n a =>
      simp [polynomialAtEnd, Polynomial.eval₂_monomial, Polynomial.eval_monomial]
      -- Need to show (T^n)(v) = λ^n • v
      have h_pow : ∀ m : ℕ, (LinearMap.baseChange K D.H ^ m) (D.genericBasis b) = lam ^ m • D.genericBasis b := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [pow_succ']
          show (LinearMap.baseChange K D.H) ((LinearMap.baseChange K D.H ^ k) (D.genericBasis b)) = _
          rw [ih, LinearMap.map_smul, h_eigen, smul_smul, pow_succ]
      rw [h_pow]
      simp [mul_smul]
  rw [h_poly_eigen]
  rw [h_eval_zero]
  simp

/-- **Integral split-spectrum annihilation in AE.3.**  Generic character-space
annihilation descends to the torsion-free lattice through injectivity of the
canonical scalar-extension map. -/
theorem elementary_splitSpectrum_annihilates
    (D : ElementaryPLieRecoverableData p R K M ι)
    (hM : Function.Injective (TensorProduct.mk R K M 1)) :
    polynomialAtEnd D.H (splitSpectrumPolynomial D.integralWeight) = 0 := by
  have h_eq : ∀ i, D.integralWeight i = (D.weight i : R) := by
    intro i
    simp [integralWeight, torusCharacterDifferential]
  have h_poly_eq : splitSpectrumPolynomial D.integralWeight =
      splitSpectrumPolynomial (fun i => (D.weight i : R)) := by
    simp [splitSpectrumPolynomial, h_eq]
  rw [h_poly_eq]
  have h_base : polynomialAtEnd (LinearMap.baseChange K D.H)
      (splitSpectrumPolynomial (fun i => (D.weight i : K))) =
      (polynomialAtEnd D.H (splitSpectrumPolynomial (fun i => (D.weight i : R)))).baseChange K := by
    have h_poly_map : splitSpectrumPolynomial (fun i => (D.weight i : K)) =
        (splitSpectrumPolynomial (fun i => (D.weight i : R))).map (algebraMap R K) := by
      simp [splitSpectrumPolynomial, Polynomial.map_prod]
    rw [h_poly_map]
    unfold polynomialAtEnd
    induction (splitSpectrumPolynomial (fun i => (D.weight i : R))) using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.map_add, Polynomial.eval₂_add]
      rw [hp, hq]
      simp [LinearMap.baseChange_add]
    | monomial n c =>
      simp only [Polynomial.map_monomial, Polynomial.eval₂_monomial]
      rw [LinearMap.baseChange_mul]
      rw [LinearMap.baseChange_pow]
      congr 1
      ext x
      simp [IsScalarTower.algebraMap_apply]
  have h_ann := elementary_generic_splitSpectrum_annihilates D
  rw [h_base] at h_ann
  ext m
  apply hM
  have h1 : (polynomialAtEnd D.H (splitSpectrumPolynomial (fun i => (D.weight i : R)))).baseChange K (1 ⊗ₜ m) = 0 :=
    congr_arg (fun f => f (1 ⊗ₜ m)) h_ann
  rw [LinearMap.baseChange_tmul] at h1
  simp only [TensorProduct.mk_apply, LinearMap.zero_apply, TensorProduct.tmul_zero]
  exact h1

/-- **Integral Lagrange projector recovered in the elementary case of AE.3.** -/
noncomputable def elementaryPLieRecoverable_projector
    (D : ElementaryPLieRecoverableData p R K M ι)
    [CharP (IsLocalRing.ResidueField R) p]
    (i : ι) : Module.End R M :=
  polynomialAtEnd D.H
    (separatedSpectrumPolynomial D.integralWeight
      D.elementary_integralWeight_pairwiseUnit i)

/-- **Generic Kronecker-delta action of the elementary AE.3 projector.**
After scalar extension, the projector indexed by `i` is the identity on generic
basis vectors of restricted character `i` and zero on all the others. -/
theorem elementary_projector_generic_action
    (D : ElementaryPLieRecoverableData p R K M ι)
    [CharP (IsLocalRing.ResidueField R) p] (i : ι) (b : D.basisIndex) :
    LinearMap.baseChange K (D.elementaryPLieRecoverable_projector i) (D.genericBasis b) =
      if i = D.basisWeight b then D.genericBasis b else 0 := by
  -- Set up the eigenvalue lam for this basis vector
  let weightsK : ι → K := fun j => algebraMap R K (D.integralWeight j)
  have weightsK_eq : ∀ j, weightsK j = (D.weight j : K) := by
    intro j
    simp [weightsK, integralWeight, torusCharacterDifferential]
  -- Key lemma: polynomialAtEnd(T)(v) = f.eval(λ) • v when T(v) = λ • v
  have h_poly_eigen : ∀ f : Polynomial K,
      polynomialAtEnd (LinearMap.baseChange K D.H) f (D.genericBasis b) =
      f.eval (weightsK (D.basisWeight b)) • D.genericBasis b := by
    intro f
    have h_eigen : LinearMap.baseChange K D.H (D.genericBasis b) = weightsK (D.basisWeight b) • D.genericBasis b := by
      rw [weightsK_eq]
      exact D.generic_action b
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp [polynomialAtEnd] at hp hq ⊢
      rw [hp, hq]
      simp [add_smul]
    | monomial n a =>
      simp [polynomialAtEnd, Polynomial.eval₂_monomial, Polynomial.eval_monomial]
      have h_pow : ∀ m : ℕ, (LinearMap.baseChange K D.H ^ m) (D.genericBasis b) = weightsK (D.basisWeight b) ^ m • D.genericBasis b := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [pow_succ']
          show (LinearMap.baseChange K D.H) ((LinearMap.baseChange K D.H ^ k) (D.genericBasis b)) = _
          rw [ih, LinearMap.map_smul, h_eigen, smul_smul, pow_succ]
      rw [h_pow]
      simp [mul_smul]
  -- Now use the Lagrange polynomial evaluation lemmas
  let pairwiseUnitK : ∀ j k, j ≠ k → IsUnit (weightsK j - weightsK k) := by
    intro j k hk
    have : weightsK j - weightsK k = algebraMap R K (D.integralWeight j - D.integralWeight k) := by
      simp [weightsK]
    rw [this]
    exact IsUnit.map (algebraMap R K) (D.elementary_integralWeight_pairwiseUnit j k hk)
  have h_eval : (separatedSpectrumPolynomial weightsK pairwiseUnitK i).eval (weightsK (D.basisWeight b)) =
      if i = D.basisWeight b then 1 else 0 := by
    split_ifs with h
    · subst h
      exact separatedSpectrumPolynomial_eval_self weightsK pairwiseUnitK (D.basisWeight b)
    · exact separatedSpectrumPolynomial_eval_other weightsK pairwiseUnitK h
  -- Now we need to show that baseChange of the projector equals polynomialAtEnd of baseChange
  unfold elementaryPLieRecoverable_projector
  -- The polynomial needs to be mapped to K
  have h_separatedSpectrumInverse_map : ∀ j,
      (algebraMap R K) (separatedSpectrumInverse D.integralWeight
        D.elementary_integralWeight_pairwiseUnit i j) =
      separatedSpectrumInverse weightsK pairwiseUnitK i j := by
    intro j
    simp only [separatedSpectrumInverse]
    split_ifs with h
    · exact map_zero (algebraMap R K)
    · simp [weightsK]
  have h_poly_map : (separatedSpectrumPolynomial D.integralWeight
      D.elementary_integralWeight_pairwiseUnit i).map (algebraMap R K) =
      separatedSpectrumPolynomial weightsK pairwiseUnitK i := by
    simp only [separatedSpectrumPolynomial]
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl ?_
    intro j _
    rw [Polynomial.map_mul, Polynomial.map_sub]
    simp [h_separatedSpectrumInverse_map j, weightsK]
  -- Show that baseChange of polynomialAtEnd = polynomialAtEnd of baseChange
  have h_baseChange_poly : ∀ f : Polynomial R,
      LinearMap.baseChange K (polynomialAtEnd D.H f) =
      polynomialAtEnd (LinearMap.baseChange K D.H) (f.map (algebraMap R K)) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp [polynomialAtEnd] at hp hq ⊢
      rw [hp, hq]
    | monomial n a =>
      simp [polynomialAtEnd, Polynomial.map_monomial]
      rw [LinearMap.baseChange_mul, LinearMap.baseChange_pow]
      congr 1
      ext x
      simp
  rw [h_baseChange_poly, h_poly_map, h_poly_eigen, h_eval]
  split_ifs with h <;> simp

/-- **Integral direct-sum character decomposition recovered in the elementary
case of AE.3.**  It is constructed from the derived unit separation and
derived annihilating relation, not assumed in the input. -/
noncomputable def elementaryPLieRecoverable_decomposition
    (D : ElementaryPLieRecoverableData p R K M ι)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1)) :
    ((i : ι) → spectralSubmodule D.H D.integralWeight
      D.elementary_integralWeight_pairwiseUnit i) ≃ₗ[R] M :=
  separatedSpectrum_decomposition D.H D.integralWeight
    D.elementary_integralWeight_pairwiseUnit
    (D.elementary_splitSpectrum_annihilates hM)

/-- **Scalar action on every recovered integral character summand in AE.3.** -/
theorem elementaryPLieRecoverable_acts_as_weight
    (D : ElementaryPLieRecoverableData p R K M ι)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1)) (i : ι)
    (x : spectralSubmodule D.H D.integralWeight
      D.elementary_integralWeight_pairwiseUnit i) :
    D.H x = D.integralWeight i • (x : M) := by
  exact separatedSpectrum_acts_as_weight D.H D.integralWeight
    D.elementary_integralWeight_pairwiseUnit
    (D.elementary_splitSpectrum_annihilates hM) i x

/-- **Recovery of the character, not merely its differential, in elementary
AE.3.**  Among the occurring noncongruent characters, equality of differential
scalars forces equality of the integer characters. -/
theorem elementary_character_eq_of_differential_eq
    (D : ElementaryPLieRecoverableData p R K M ι)
    [CharP (IsLocalRing.ResidueField R) p] {i j : ι}
    (h : D.integralWeight i = D.integralWeight j) : D.weight i = D.weight j := by
  by_contra hne
  have hij : i ≠ j := fun heq => hne (heq ▸ rfl)
  have hndvd := D.weight_nondivisible i j hij
  have hunit := isUnit_torusCharacterDifferential_sub p (R := R) hndvd
  have hdsub : torusCharacterDifferential R (D.weight i) - torusCharacterDifferential R (D.weight j) = 0 := by
    show torusCharacterDifferential R (D.weight i) - torusCharacterDifferential R (D.weight j) = 0
    rw [sub_eq_zero]
    convert h using 1 <;> rfl
  exact hunit.ne_zero hdsub

end ElementaryPLieRecoverableData
end VasiuICM

#print axioms VasiuICM.ElementaryPLieRecoverableData.elementary_pairwiseUnit
#print axioms VasiuICM.ElementaryPLieRecoverableData.elementary_splitSpectrum_annihilates
#print axioms VasiuICM.ElementaryPLieRecoverableData.elementary_projector_generic_action
#print axioms VasiuICM.ElementaryPLieRecoverableData.elementaryPLieRecoverable_decomposition
#print axioms VasiuICM.ElementaryPLieRecoverableData.elementary_character_eq_of_differential_eq
