import RequestProject.Conditional.PolynomiallyRepresentedRootFamily
import RequestProject.Concrete.GeneralLinearRootSubgroup
import RequestProject.Verified.RootStringPrimitiveCoordinate
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic.SplitIfs

/-!
# Integral Chevalley root strings

This file formalizes the representation-theoretic adapter used in the corrected
fourth step of Vasiu's AE.3 argument.  Its source interface is the standard
integral root-string formula for an actual normalized Chevalley root
homomorphism.  Coordinate polynomials, their degree bound, their linear
coefficient, and comparison with the truncated exponential are derived.
-/

namespace VasiuICM

open scoped BigOperators

universe uR uN

variable {R : Type uR} [CommRing R]
variable {n : Type uN} [Fintype n] [DecidableEq n]

/-- **Based integral root-string decomposition used in the fourth step of
AE.3.**  A string of `length σ + 1` basis vectors is indexed from zero through
`length σ`.  The displayed matrix-entry formula says that the integral root
operator raises one position and kills the terminal position. -/
structure IntegralChevalleyRootStringData
    (R : Type uR) [CommRing R]
    (n : Type uN) [Fintype n] [DecidableEq n] where
  String : Type uN
  stringFintype : Fintype String
  stringDecidableEq : DecidableEq String
  length : String → ℕ
  basisIndex : (σ : String) → Fin (length σ + 1) → n
  basisIndex_bijective :
    Function.Bijective (fun x : Σ σ, Fin (length σ + 1) => basisIndex x.1 x.2)
  rootMatrix : Matrix n n R
  raisingCoefficient : (σ : String) → Fin (length σ) → R
  rootMatrix_action : ∀ (σ τ : String) (q : Fin (length σ + 1))
      (r : Fin (length τ + 1)),
    rootMatrix (basisIndex σ q) (basisIndex τ r) =
      if hστ : σ = τ then
        if hnext : q.val = r.val + 1 then
          raisingCoefficient σ ⟨r.val, by omega⟩
        else 0
      else 0

attribute [instance] IntegralChevalleyRootStringData.stringFintype
attribute [instance] IntegralChevalleyRootStringData.stringDecidableEq

namespace IntegralChevalleyRootStringData

/-- **Equivalence between the disjoint union of root-string positions and the
chosen representation basis in AE.3.** -/
noncomputable def basisEquiv (D : IntegralChevalleyRootStringData R n) :
    (Σ σ, Fin (D.length σ + 1)) ≃ n :=
  Equiv.ofBijective (fun x => D.basisIndex x.1 x.2) D.basisIndex_bijective

/-- **Root-string dimension used in Vasiu's invariant `s(H',M)`.** -/
def stringDimension (D : IntegralChevalleyRootStringData R n) (σ : D.String) : ℕ :=
  D.length σ + 1

/-- **Maximum dimension of the finitely many integral root strings.** -/
noncomputable def maxRootStringDimension
    (D : IntegralChevalleyRootStringData R n) : ℕ :=
  Finset.univ.sup D.stringDimension

/-- **Every root-string dimension is bounded by the finite maximum.** -/
theorem stringDimension_le_maxRootStringDimension
    (D : IntegralChevalleyRootStringData R n) (σ : D.String) :
    D.stringDimension σ ≤ D.maxRootStringDimension := by
  classical
  exact Finset.le_sup (Finset.mem_univ σ)

end IntegralChevalleyRootStringData

/-- **Explicit integral divided-power polynomial on one pair of root-string
basis positions.**  This is the formula required from standard Chevalley
representation theory: the `k`th coefficient moves position `r` to `r+k` in
the same string and vanishes otherwise. -/
noncomputable def chevalleyRootStringPolynomial
    (D : IntegralChevalleyRootStringData R n)
    (c : (σ : D.String) → ℕ → ℕ → R)
    (σ τ : D.String) (q : Fin (D.length σ + 1))
    (r : Fin (D.length τ + 1)) : Polynomial R :=
  if hστ : σ = τ then
    ∑ k ∈ Finset.range (D.length σ + 1),
      if q.val = r.val + k then Polynomial.C (c σ r.val k) * Polynomial.X ^ k
      else 0
  else 0

/-- **Standard integral Chevalley root-homomorphism formula interface in the
fourth step of AE.3.**  It supplies the actual normalized natural family and
the explicit divided-power root-string formula, but no preconstructed
coordinate matrix, degree bound, bounded family, or exponential equality. -/
structure ChevalleyRootHomomorphismFormulaData
    (D : IntegralChevalleyRootStringData R n) where
  family : RootMatrixOneParameterFamily.{uR, uN, uR} R n
  dividedPowerCoefficient :
    (σ : D.String) → ℕ → ℕ → R
  family_entry_formula : ∀ (A : Type uR) [CommRing A] [Algebra R A]
      (t : A) (σ τ : D.String) (q : Fin (D.length σ + 1))
      (r : Fin (D.length τ + 1)),
    ((family.map A t : Matrix n n A) (D.basisIndex σ q) (D.basisIndex τ r)) =
      Polynomial.eval₂ (algebraMap R A) t
        (chevalleyRootStringPolynomial D dividedPowerCoefficient σ τ q r)
  coefficient_zero : ∀ (σ : D.String) (r : ℕ) (hr : r ≤ D.length σ),
    dividedPowerCoefficient σ r 0 = 1
  coefficient_one : ∀ (σ : D.String) (r : Fin (D.length σ)),
    dividedPowerCoefficient σ r.val 1 = D.raisingCoefficient σ r
  coefficient_vanishes_past_string : ∀ (σ : D.String)
      (r k : ℕ), D.length σ < r + k →
    dividedPowerCoefficient σ r k = 0

namespace ChevalleyRootHomomorphismFormulaData

/-- **Actual coordinate-polynomial matrix constructed from the integral
Chevalley root-string formula in AE.3.** -/
noncomputable def chevalleyCoordinatePolynomial
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D) : Matrix n n (Polynomial R) :=
  fun i j =>
    let qi := D.basisEquiv.symm i
    let rj := D.basisEquiv.symm j
    chevalleyRootStringPolynomial D F.dividedPowerCoefficient qi.1 rj.1 qi.2 rj.2

/-- **The constructed Chevalley coordinate matrix represents the actual
normalized root homomorphism over every extension algebra and parameter.** -/
theorem chevalleyCoordinatePolynomial_represents
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    (A : Type uR) [CommRing A] [Algebra R A] (t : A) (i j : n) :
    ((F.family.map A t : Matrix n n A) i j) =
      Polynomial.eval₂ (algebraMap R A) t (F.chevalleyCoordinatePolynomial i j) := by
  let qi := D.basisEquiv.symm i
  let rj := D.basisEquiv.symm j
  have hi : D.basisIndex qi.1 qi.2 = i := D.basisEquiv.apply_symm_apply i
  have hj : D.basisIndex rj.1 rj.2 = j := D.basisEquiv.apply_symm_apply j
  have hqi : D.basisEquiv.symm (D.basisIndex qi.1 qi.2) = qi := D.basisEquiv.symm_apply_apply ⟨qi.1, qi.2⟩
  have hrj : D.basisEquiv.symm (D.basisIndex rj.1 rj.2) = rj := D.basisEquiv.symm_apply_apply ⟨rj.1, rj.2⟩
  rw [← hi, ← hj, chevalleyCoordinatePolynomial, hqi, hrj]
  exact F.family_entry_formula A t qi.1 rj.1 qi.2 rj.2

/-- **Polynomially represented actual root family derived from the standard
integral root-string formula, rather than assumed as source data.** -/
noncomputable def toPolynomiallyRepresentedRootFamily
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D) :
    PolynomiallyRepresentedRootFamily R n where
  family := F.family
  coordinatePolynomial := F.chevalleyCoordinatePolynomial
  represents := F.chevalleyCoordinatePolynomial_represents

/-- **Degree bound for the constructed Chevalley coordinates.**  If every
string has dimension at most `s` and `s ≤ p`, every occurring exponent is at
most `dimension - 1`, hence strictly below `p`; the zero-polynomial case is
included through `WithBot ℕ`. -/
theorem chevalleyCoordinatePolynomial_degree_lt
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    {s p : ℕ} (hdim : ∀ σ, D.stringDimension σ ≤ s) (hsp : s ≤ p)
    (i j : n) : (F.chevalleyCoordinatePolynomial i j).degree < p := by
  -- Unfold the definition of chevalleyCoordinatePolynomial
  show Polynomial.degree (chevalleyRootStringPolynomial D F.dividedPowerCoefficient
      (D.basisEquiv.symm i).1 (D.basisEquiv.symm j).1 (D.basisEquiv.symm i).2 (D.basisEquiv.symm j).2) < p
  -- Let's name the strings and indices
  set σ := (D.basisEquiv.symm i).1
  set τ := (D.basisEquiv.symm j).1
  set q := (D.basisEquiv.symm i).2
  set r := (D.basisEquiv.symm j).2
  -- Unfold chevalleyRootStringPolynomial
  rw [chevalleyRootStringPolynomial]
  split_ifs with hστ
  · -- Case σ = τ
    -- The sum has degree at most D.length σ < p
    -- Every term has degree ≤ D.length σ
    have h_bound : ∀ k ∈ Finset.range (D.length σ + 1),
        Polynomial.degree (if ↑q = ↑r + k then Polynomial.C (F.dividedPowerCoefficient σ r k) * Polynomial.X ^ k else 0) ≤ k := by
      intro k hk
      split_ifs with h
      · exact Polynomial.degree_C_mul_X_pow_le _ _
      · simp
    -- Now bound the degree of the sum by the sup of degrees of terms
    have h_sum_bound : Polynomial.degree (∑ k ∈ Finset.range (D.length σ + 1),
        if ↑q = ↑r + k then Polynomial.C (F.dividedPowerCoefficient σ r k) * Polynomial.X ^ k else 0)
        ≤ Finset.sup (Finset.range (D.length σ + 1)) (fun k => Polynomial.degree (if ↑q = ↑r + k
            then Polynomial.C (F.dividedPowerCoefficient σ r k) * Polynomial.X ^ k else 0)) := by
      exact Polynomial.degree_sum_le _ _
    -- The sup of degrees is at most D.length σ
    have h_sup_le : Finset.sup (Finset.range (D.length σ + 1)) (fun k => Polynomial.degree (if ↑q = ↑r + k
          then Polynomial.C (F.dividedPowerCoefficient σ r k) * Polynomial.X ^ k else 0)) ≤ D.length σ := by
      apply Finset.sup_le
      intro k hk
      exact le_trans (h_bound k hk) (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    -- stringDimension σ = D.length σ + 1 ≤ s ≤ p, so D.length σ < p
    have h_dim : D.stringDimension σ ≤ s := hdim σ
    rw [IntegralChevalleyRootStringData.stringDimension] at h_dim
    have h_lt_p : D.length σ < p := by omega
    calc Polynomial.degree (∑ k ∈ Finset.range (D.length σ + 1),
          if ↑q = ↑r + k then Polynomial.C (F.dividedPowerCoefficient σ r k) * Polynomial.X ^ k else 0)
        ≤ Finset.sup (Finset.range (D.length σ + 1)) (fun k => Polynomial.degree (if ↑q = ↑r + k
            then Polynomial.C (F.dividedPowerCoefficient σ r k) * Polynomial.X ^ k else 0)) := h_sum_bound
      _ ≤ D.length σ := h_sup_le
      _ < p := WithBot.coe_lt_coe.mpr h_lt_p
  · -- Case σ ≠ τ
    simp

/-- **Linear coefficient of the constructed Chevalley coordinate matrix.**
The coefficient of `t` is exactly the integral root operator, by the adjacent
root-string action formula and the standard coefficient-one formula. -/
theorem chevalleyCoordinatePolynomial_coeff_one
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D) (i j : n) :
    (F.chevalleyCoordinatePolynomial i j).coeff 1 = D.rootMatrix i j := by
  unfold chevalleyCoordinatePolynomial
  simp only
  let qi := D.basisEquiv.symm i
  let rj := D.basisEquiv.symm j
  unfold chevalleyRootStringPolynomial
  split_ifs with hστ
  · -- Simplify the polynomial coefficient
    -- Use the fact that the sum's coefficient at 1 is the k=1 term (if condition holds)
    set qi := D.basisEquiv.symm i
    set rj := D.basisEquiv.symm j
    have hcoeff : ∀ b : ℕ,
      (if qi.snd.val = rj.snd.val + b
       then Polynomial.C (F.dividedPowerCoefficient qi.1 rj.snd.val b) * Polynomial.X ^ b
       else 0 : Polynomial R).coeff 1 =
      if b = 1 ∧ qi.snd.val = rj.snd.val + 1
      then F.dividedPowerCoefficient qi.1 rj.snd.val 1
      else 0 := by
      intro b
      by_cases hb : b = 1
      · subst hb
        simp only [pow_one]
        by_cases hcond : qi.snd.val = rj.snd.val + 1
        · simp [hcond, Polynomial.coeff_C_mul_X]
        · simp [hcond, Polynomial.coeff_C_mul_X]
      · by_cases hcond : qi.snd.val = rj.snd.val + b
        · simp only [hcond, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
          simp [Ne.symm hb]
          intro h; exact False.elim (hb h)
        · simp only [hcond, ↓reduceIte, Polynomial.coeff_zero]
          simp only [hb, and_false, ↓reduceIte]
          rfl
    simp [← Polynomial.sum_def]
    simp_rw [hcoeff]
    -- Now the goal is ∑ b ∈ ..., (if b = 1 ∧ ... then ... else 0) = D.rootMatrix i j
    have hi : D.basisIndex qi.1 qi.2 = i := D.basisEquiv.apply_symm_apply i
    have hj : D.basisIndex rj.1 rj.2 = j := D.basisEquiv.apply_symm_apply j
    rw [hi.symm, hj.symm]
    rw [D.rootMatrix_action qi.1 rj.1 qi.2 rj.2]
    simp [hστ]
    -- The sum simplifies to one term when conditions are right
    rw [Finset.sum_eq_single 1]
    · simp only [true_and]
      split_ifs <;> try rfl
      · rename_i hcond
        have h_len_eq : D.length qi.1 = D.length rj.1 := by rw [hστ]
        have h_r_len : rj.2.val < D.length rj.1 := by omega
        rw [F.coefficient_one rj.1 ⟨rj.2.val, h_r_len⟩]
        congr 1
        rw [hστ]
        congr 1
        · exact h_len_eq.symm
        · simp [hστ]
    · intro k hk hne
      simp [hne]
    · intro hk
      -- This means D.length rj.fst = 0, so qi.snd.val = 0 and rj.snd.val = 0
      -- The condition ↑qi.snd = ↑rj.snd + 1 becomes 0 = 1, which is false
      have h_len_zero : D.length rj.1 = 0 := by contrapose! hk; simp [Finset.mem_range]; omega
      simp only [eq_comm, and_true]
      split_ifs with hcond
      · -- When D.length rj.fst = 0, rj.snd : Fin 1 so rj.snd.val = 0
        -- And qi.snd : Fin 1 so qi.snd.val = 0, contradicting hcond : 0 = 1
        have h_qi_lt : qi.snd.val < 1 := by
          have h_eq : D.length qi.fst = D.length rj.fst := by rw [hστ]
          omega
        omega
      · rfl
  · simp only [Polynomial.coeff_zero]
    have hi : D.basisIndex (D.basisEquiv.symm i).1 (D.basisEquiv.symm i).2 = i :=
      D.basisEquiv.apply_symm_apply i
    have hj : D.basisIndex (D.basisEquiv.symm j).1 (D.basisEquiv.symm j).2 = j :=
      D.basisEquiv.apply_symm_apply j
    rw [← hi, ← hj]
    rw [D.rootMatrix_action]
    simp [hστ]

/-- **Bounded polynomial root-family package derived from the actual Chevalley
formula and Vasiu's string-dimension bound.** -/
noncomputable def toBoundedPolynomialRootFamilyData
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    {s p : ℕ} (hdim : ∀ σ, D.stringDimension σ ≤ s) (hsp : s ≤ p)
    (hp2 : 2 ≤ p) (factorialUnits : ∀ k < p, IsUnit ((k.factorial : ℕ) : R)) :
    BoundedPolynomialRootFamilyData p R n where
  polynomialFamily := F.toPolynomiallyRepresentedRootFamily
  degree_lt := F.chevalleyCoordinatePolynomial_degree_lt hdim hsp
  differential := D.rootMatrix
  coeff_one := F.chevalleyCoordinatePolynomial_coeff_one
  two_le := hp2
  factorialUnits := factorialUnits

/-- **Actual normalized Chevalley root family equals the canonical truncated
exponential over every extension algebra and parameter.** -/
theorem chevalleyRootFamily_eq_rootMatrixOneParameter
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    {s p : ℕ} (hdim : ∀ σ, D.stringDimension σ ≤ s) (hsp : s ≤ p)
    (hp2 : 2 ≤ p) (factorialUnits : ∀ k < p, IsUnit ((k.factorial : ℕ) : R))
    (A : Type uR) [CommRing A] [Algebra R A] (t : A) :
    let B := F.toBoundedPolynomialRootFamilyData hdim hsp hp2 factorialUnits
    ((F.family.map A t : Matrix n n A)) =
      ((rootMatrixOneParameter_natural (Nat.zero_lt_of_lt hp2) factorialUnits
        D.rootMatrix
        (B.toBoundedMatrixPolynomialFamily.bounded_additive_differential_pow_p_eq_zero
          D.rootMatrix hp2
          B.toBoundedMatrixPolynomialFamily_isAdditive
          B.toBoundedMatrixPolynomialFamily_isUnital
          B.toBoundedMatrixPolynomialFamily_differentialIs
          factorialUnits)).map A t : Matrix n n A) := by
  exact BoundedPolynomialRootFamilyData.polynomiallyRepresentedRootFamily_eq_truncatedExponential
    (F.toBoundedPolynomialRootFamilyData hdim hsp hp2 factorialUnits) A t

/-- **Terminal adjacent pair source hypothesis.**  It records one nontrivial
string whose last raising coefficient is a unit; no primitive coordinate is
stored. -/
structure UnitTerminalAdjacentData
    (D : IntegralChevalleyRootStringData R n) where
  string : D.String
  positiveLength : 0 < D.length string
  terminalCoefficient_isUnit :
    IsUnit (D.raisingCoefficient string ⟨D.length string - 1, by omega⟩)

/-- **Adjacent root-string data constructed from the terminal pair in a
nontrivial integral Chevalley string.** -/
noncomputable def terminalAdjacentData
    (D : IntegralChevalleyRootStringData R n)
    (U : UnitTerminalAdjacentData D) :
    IntegralRootStringAdjacentData D.rootMatrix := by
  classical
  have hpos : 0 < D.length U.string := U.positiveLength
  have hpred : D.length U.string - 1 + 1 = D.length U.string := Nat.sub_add_cancel (by omega)
  let last : Fin (D.length U.string + 1) := ⟨D.length U.string, by omega⟩
  let prev : Fin (D.length U.string + 1) :=
    ⟨D.length U.string - 1, by omega⟩
  refine
    { row := D.basisIndex U.string last
      col := D.basisIndex U.string prev
      offDiagonal := ?_
      coefficient := D.raisingCoefficient U.string
        ⟨D.length U.string - 1, by omega⟩
      coefficient_isUnit := U.terminalCoefficient_isUnit
      selectedColumn := ?_
      nextColumn := ?_ }
  · intro h
    have hp : (⟨U.string, last⟩ : Σ σ, Fin (D.length σ + 1)) =
        ⟨U.string, prev⟩ := D.basisIndex_bijective.1 h
    have hv : last.val = prev.val := congrArg (fun x => x.2.val) hp
    simp [last, prev] at hv
    exact (Nat.ne_of_gt hpos) (by omega)
  · intro i
    rcases D.basisIndex_bijective.2 i with ⟨⟨σ, q⟩, rfl⟩
    rw [D.rootMatrix_action]
    by_cases hs : σ = U.string
    · subst σ
      simp only [dite_true]
      by_cases hn : q.val = prev.val + 1
      · have hq : q = last := by
          apply Fin.ext
          simp [last, prev] at hn ⊢
          simpa [hpred] using! hn
        subst q
        simp [last, prev, hpred]
      · have hne : D.basisIndex U.string q ≠ D.basisIndex U.string last := by
          intro heq
          have hp : (⟨U.string, q⟩ : Σ σ, Fin (D.length σ + 1)) =
              ⟨U.string, last⟩ := D.basisIndex_bijective.1 heq
          have hv : q.val = last.val := congrArg (fun x => x.2.val) hp
          apply hn
          simp [last, prev] at hv ⊢
          omega
        simp [hn, hne]
    · have hne : D.basisIndex σ q ≠ D.basisIndex U.string last := by
        intro heq
        have hp : (⟨σ, q⟩ : Σ σ, Fin (D.length σ + 1)) =
            ⟨U.string, last⟩ := D.basisIndex_bijective.1 heq
        exact hs (congrArg Sigma.fst hp)
      simp [hs, hne]
  · intro i
    rcases D.basisIndex_bijective.2 i with ⟨⟨σ, q⟩, rfl⟩
    rw [D.rootMatrix_action]
    by_cases hs : σ = U.string
    · subst σ
      simp only [dite_true]
      have hn : q.val ≠ last.val + 1 := by
        simp [last]
        omega
      simp [hn]
    · simp [hs]

/-- **Primitive coordinate for the actual Chevalley root operator, derived
from a unit terminal adjacent coefficient rather than supplied separately.** -/
noncomputable def chevalleyRootCoordinateData
    (D : IntegralChevalleyRootStringData R n)
    (U : UnitTerminalAdjacentData D) (p : ℕ) :
    RootCoordinateData D.rootMatrix p :=
  RootCoordinateData.of_rootStringBasis D.rootMatrix (terminalAdjacentData D U)

/-- The integral Chevalley root operator is `p`-nilpotent under Vasiu's root-
string dimension bound. -/
theorem chevalleyRootMatrix_pow_eq_zero
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    {s p : ℕ} (hdim : ∀ σ, D.stringDimension σ ≤ s) (hsp : s ≤ p)
    (hp2 : 2 ≤ p) (factorialUnits : ∀ k < p, IsUnit ((k.factorial : ℕ) : R)) :
    D.rootMatrix ^ p = 0 := by
  let B := F.toBoundedPolynomialRootFamilyData hdim hsp hp2 factorialUnits
  exact B.toBoundedMatrixPolynomialFamily.bounded_additive_differential_pow_p_eq_zero
    D.rootMatrix hp2
    B.toBoundedMatrixPolynomialFamily_isAdditive
    B.toBoundedMatrixPolynomialFamily_isUnital
    B.toBoundedMatrixPolynomialFamily_differentialIs factorialUnits

/-- **The normalized Chevalley root family as an actual morphism
`𝔾ₐ → GL_n`.** -/
noncomputable def representedChevalleyRootHom
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    {s p : ℕ} (hdim : ∀ σ, D.stringDimension σ ≤ s) (hsp : s ≤ p)
    (hp2 : 2 ≤ p) (factorialUnits : ∀ k < p, IsUnit ((k.factorial : ℕ) : R)) :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup n R) :=
  GeneralLinearRootSubgroup.hom (Nat.zero_lt_of_lt hp2) factorialUnits
    D.rootMatrix
    (F.chevalleyRootMatrix_pow_eq_zero hdim hsp hp2 factorialUnits)

/-- **The normalized Chevalley root subgroup as an actual closed subgroup of
represented `GL_n`.**  The former abstract affine/open-factorization
interfaces are not used. -/
noncomputable def representedChevalleyRootSubgroup
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    (U : UnitTerminalAdjacentData D)
    {s p : ℕ} (hdim : ∀ σ, D.stringDimension σ ≤ s) (hsp : s ≤ p)
    (hp2 : 2 ≤ p) (factorialUnits : ∀ k < p, IsUnit ((k.factorial : ℕ) : R)) :
    (GeneralLinearCoordinate.affineGroup n R).ClosedSubgroup :=
  GeneralLinearRootSubgroup.closedSubgroup hp2 factorialUnits D.rootMatrix
    (F.chevalleyRootMatrix_pow_eq_zero hdim hsp hp2 factorialUnits)
    (chevalleyRootCoordinateData D U p)

/-- The represented Chevalley root subgroup has coordinate algebra `R[T]`. -/
noncomputable def representedChevalleyRootCoordinateEquiv
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    (U : UnitTerminalAdjacentData D)
    {s p : ℕ} (hdim : ∀ σ, D.stringDimension σ ≤ s) (hsp : s ≤ p)
    (hp2 : 2 ≤ p) (factorialUnits : ∀ k < p, IsUnit ((k.factorial : ℕ) : R)) :
    ((GeneralLinearCoordinate.affineGroup n R).Coord ⧸
      (F.representedChevalleyRootSubgroup U hdim hsp hp2 factorialUnits).ideal.toIdeal)
        ≃ₐ[R] Polynomial R :=
  GeneralLinearRootSubgroup.coordinateQuotientEquiv hp2 factorialUnits
    D.rootMatrix
    (F.chevalleyRootMatrix_pow_eq_zero hdim hsp hp2 factorialUnits)
    (chevalleyRootCoordinateData D U p)

/-- **Surjectivity of the explicit canonical coordinate pullback, transported
to the actual Chevalley family after root-string recovery.** -/
theorem chevalleyCoordinatePullback_surjective
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    (U : UnitTerminalAdjacentData D)
    {s p : ℕ} (hdim : ∀ σ, D.stringDimension σ ≤ s) (hsp : s ≤ p)
    (hp2 : 2 ≤ p) (factorialUnits : ∀ k < p, IsUnit ((k.factorial : ℕ) : R)) :
    Function.Surjective (rootMatrixCoordinatePullback factorialUnits D.rootMatrix) := by
  exact rootMatrixExp_coordinateRing_surjective hp2 factorialUnits D.rootMatrix
    (chevalleyRootCoordinateData D U p)

/-- **Extensional equality of natural matrix one-parameter families.** -/
theorem rootMatrixOneParameterFamily_ext
    (F G : RootMatrixOneParameterFamily.{uR, uN, uR} R n)
    (h : ∀ (A : Type uR) [CommRing A] [Algebra R A] (t : A),
      (F.map A t : Matrix n n A) = (G.map A t : Matrix n n A)) : F = G := by
  cases F with
  | mk fm fz fa fn =>
    cases G with
    | mk gm gz ga gn =>
      simp only at h
      have hm : fm = gm := by
        funext A instC instA t
        apply Units.ext
        exact h A t
      subst gm
      rfl

/-- **Closed-immersion conclusion for the actual Chevalley root family,
relative only to the existing affine and determinant-open interfaces.** -/
theorem chevalleyRootFamily_closedImmersion
    (affine : RootMatrixAffineClosedImmersionInterface)
    (openFactor : RootMatrixOpenFactorizationInterface affine)
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    (U : UnitTerminalAdjacentData D)
    {s p : ℕ} (hdim : ∀ σ, D.stringDimension σ ≤ s) (hsp : s ≤ p)
    (hp2 : 2 ≤ p) (factorialUnits : ∀ k < p, IsUnit ((k.factorial : ℕ) : R)) :
    openFactor.ClosedInGL F.family
      (rootMatrixCoordinatePullback factorialUnits D.rootMatrix) := by
  let B := F.toBoundedPolynomialRootFamilyData hdim hsp hp2 factorialUnits
  let Xp : D.rootMatrix ^ p = 0 :=
    B.toBoundedMatrixPolynomialFamily.bounded_additive_differential_pow_p_eq_zero
      D.rootMatrix hp2
      B.toBoundedMatrixPolynomialFamily_isAdditive
      B.toBoundedMatrixPolynomialFamily_isUnital
      B.toBoundedMatrixPolynomialFamily_differentialIs factorialUnits
  have heq : F.family = rootMatrixOneParameter_natural
      (Nat.zero_lt_of_lt hp2) factorialUnits D.rootMatrix Xp := by
    apply rootMatrixOneParameterFamily_ext
    intro A _ _ t
    exact F.chevalleyRootFamily_eq_rootMatrixOneParameter hdim hsp hp2 factorialUnits A t
  rw [heq]
  exact rootMatrixOneParameter_closedImmersion affine openFactor hp2 factorialUnits
    D.rootMatrix Xp (chevalleyRootCoordinateData D U p)

end ChevalleyRootHomomorphismFormulaData
end VasiuICM

#print axioms VasiuICM.ChevalleyRootHomomorphismFormulaData.chevalleyCoordinatePolynomial_represents
#print axioms VasiuICM.ChevalleyRootHomomorphismFormulaData.chevalleyCoordinatePolynomial_degree_lt
#print axioms VasiuICM.ChevalleyRootHomomorphismFormulaData.chevalleyCoordinatePolynomial_coeff_one
#print axioms VasiuICM.ChevalleyRootHomomorphismFormulaData.chevalleyRootFamily_eq_rootMatrixOneParameter
#print axioms VasiuICM.ChevalleyRootHomomorphismFormulaData.chevalleyRootCoordinateData
#print axioms VasiuICM.ChevalleyRootHomomorphismFormulaData.chevalleyCoordinatePullback_surjective
#print axioms VasiuICM.ChevalleyRootHomomorphismFormulaData.chevalleyRootFamily_closedImmersion
