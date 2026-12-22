import RequestProject.Verified.TruncatedExponential
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Matrix root one-parameter subgroups

This file formalizes the matrix-coordinate part of the sentence in the proof of
Proposition `prop:lie-recovery`, §3.2 of `Vasiu_integral_models_streamlined.tex`
that the integral truncated exponential realizes an additive root subgroup in
`GL(M)`.  It does not identify the resulting subgroup with a Chevalley root
subgroup.
-/

namespace VasiuICM

open scoped BigOperators

universe uR uN uA uB

section MatrixExponential

variable {R : Type uR} [CommRing R]
variable {n : Type uN} [Fintype n] [DecidableEq n]

/-- **Matrix truncated exponential from Proposition `prop:lie-recovery`, §3.2.**
This is the existing verified endomorphism truncated exponential transported
through the standard matrix/endomorphism algebra equivalence. -/
noncomputable def rootMatrixExp (p : ℕ)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (t : R) : Matrix n n R :=
  (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R)).symm
    (truncatedExp p factorialUnits (t • Matrix.toLinAlgEquiv' X))

/-- **Identity parameter for Proposition `prop:lie-recovery`, §3.2.** -/
@[simp] theorem rootMatrixExp_zero {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) : rootMatrixExp p factorialUnits X 0 = 1 := by
  simp [rootMatrixExp, zero_smul, truncatedExp_zero hp]

/-- **Additive law for the matrix family in Proposition `prop:lie-recovery`, §3.2.** -/
theorem rootMatrixExp_add {p : ℕ}
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) (s t : R) :
    rootMatrixExp p factorialUnits X s * rootMatrixExp p factorialUnits X t =
      rootMatrixExp p factorialUnits X (s + t) := by
  -- Use the matrix/End isomorphism to translate to truncatedExp
  let e := (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R))
  have h_X_pow : (e X) ^ p = 0 := by
    rw [← map_pow e X p, X_pow_p, map_zero e]
  -- Rewrite rootMatrixExp in terms of truncatedExp
  unfold rootMatrixExp
  -- The ring equiv preserves multiplication, so we rewrite
  have key : ∀ a b : Module.End R (n → R), e.symm a * e.symm b = e.symm (a * b) := fun a b => by
    apply_fun (e ·) using e.injective
    simp [e.apply_symm_apply]
  rw [key]
  -- Use truncatedExp_smul_product_expansion
  rw [truncatedExp_smul_product_expansion factorialUnits (e X) s t]
  -- Use truncatedExp_nilpotent_convolution
  rw [truncatedExp_nilpotent_convolution factorialUnits (e X) h_X_pow s t]

/-- **Explicit inverse on the right for the matrix family in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem rootMatrixExp_mul_neg {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) (t : R) :
    rootMatrixExp p factorialUnits X t * rootMatrixExp p factorialUnits X (-t) = 1 := by
  rw [rootMatrixExp_add factorialUnits X X_pow_p t (-t)]
  simp [rootMatrixExp_zero hp factorialUnits X]

/-- **Explicit inverse on the left for the matrix family in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem rootMatrixExp_neg_mul {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) (t : R) :
    rootMatrixExp p factorialUnits X (-t) * rootMatrixExp p factorialUnits X t = 1 := by
  rw [rootMatrixExp_add factorialUnits X X_pow_p (-t) t]
  simp [rootMatrixExp_zero hp factorialUnits X]

/-- **Invertibility of the matrix family in Proposition `prop:lie-recovery`, §3.2.** -/
theorem rootMatrixExp_isUnit {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) (t : R) :
    IsUnit (rootMatrixExp p factorialUnits X t) := by
  exact (Units.mkOfMulEqOne (rootMatrixExp p factorialUnits X t)
    (rootMatrixExp p factorialUnits X (-t))
    (rootMatrixExp_mul_neg hp factorialUnits X X_pow_p t)).isUnit

/-- **Explicit `GL_n`-valued matrix exponential from Proposition
`prop:lie-recovery`, §3.2.**  Its inverse is the value at `-t`. -/
noncomputable def rootMatrixExpGL {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) (t : R) :
    Matrix.GeneralLinearGroup n R :=
  ⟨rootMatrixExp p factorialUnits X t,
   rootMatrixExp p factorialUnits X (-t),
   rootMatrixExp_mul_neg hp factorialUnits X X_pow_p t,
   rootMatrixExp_neg_mul hp factorialUnits X X_pow_p t⟩

/-- **Additive group homomorphism into `GL_n` from Proposition
`prop:lie-recovery`, §3.2.** -/
noncomputable def rootMatrixOneParameter {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) :
    Multiplicative R →* Matrix.GeneralLinearGroup n R where
  toFun t := rootMatrixExpGL hp factorialUnits X X_pow_p t.toAdd
  map_one' := Units.ext (rootMatrixExp_zero hp factorialUnits X)
  map_mul' s t := Units.ext (rootMatrixExp_add factorialUnits X X_pow_p s.toAdd t.toAdd).symm

/-- **Functor-of-points naturality of the root family in Proposition
`prop:lie-recovery`, §3.2.**  Entrywise application of an arbitrary ring map
commutes with the matrix exponential. -/
theorem rootMatrixExp_map {S : Type uA} [CommRing S] (f : R →+* S)
    {p : ℕ} (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (t : R) :
    (rootMatrixExp p factorialUnits X t).map f =
      rootMatrixExp p (fun i hi => by simpa using! (factorialUnits i hi).map f)
        (X.map f) (f t) := by
  -- Use extensionality on matrix entries
  ext i j
  simp [rootMatrixExp, truncatedExp, Matrix.sum_apply]
  -- Now we need to show equality of sums
  apply Finset.sum_congr rfl
  intro k _
  -- Need: f (factorialInverseCoefficient ...) * f (((t • X) ^ k) i j) = 
  --       factorialInverseCoefficient ... * ((f t • ...) ^ k) (Pi.single j 1) i
  -- First prove the factorialInverseCoefficient parts are equal
  have h_coeff : f (factorialInverseCoefficient factorialUnits k) = 
      factorialInverseCoefficient (fun i hi => by simpa using! (factorialUnits i hi).map f) k := by
    simp [factorialInverseCoefficient]
    have hu : IsUnit ((k : ℕ).factorial : R) := factorialUnits k k.isLt
    have huf : IsUnit ((k : ℕ).factorial : S) := by simpa using! hu.map f
    -- Need: f ↑(hu.unit⁻¹) = ↑(huf.unit⁻¹)
    have hmap : huf.unit = (Units.map f.toMonoidHom) hu.unit := by
      apply Units.ext
      simp
    -- Need: f ↑hu.unit⁻¹ = ↑((Units.map f.toMonoidHom) hu.unit)⁻¹
    conv_rhs => 
      arg 1
      rw [hmap]
    -- Now need: f ↑hu.unit⁻¹ = ↑((Units.map f.toMonoidHom) hu.unit)⁻¹
    -- By definition of Units.map: ↑((Units.map f.toMonoidHom) u) = f ↑u
    -- So ↑((Units.map f.toMonoidHom) hu.unit)⁻¹ = f ↑(hu.unit⁻¹)
    simp
  rw [h_coeff]
  -- Now need: f (((t • X) ^ k) i j) = ((f t • Matrix.toLinAlgEquiv' (X.map f)) ^ k) (Pi.single j 1) i
  -- First show (t • X)^k mapped by f = (f t • (X.map f))^k
  have h_pow : ∀ m : ℕ, ((t • X) ^ m).map f = (f t • X.map f) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.map_mul, ih, pow_succ]
      simp [Matrix.map, RingHom.map_mul]
      ext i j
      simp [Matrix.mul_apply, Matrix.smul_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      ring
  -- Now use h_pow to rewrite the LHS
  have h_lhs : f (((t • X) ^ (k : ℕ)) i j) = ((f t • X.map f) ^ (k : ℕ)) i j := by
    have := congr_fun₂ (h_pow (k : ℕ)) i j
    simp at this
    exact this
  rw [h_lhs]
  congr 1
  -- Need: ((f t • X.map f) ^ k) i j = ((f t • Matrix.toLinAlgEquiv' (X.map f)) ^ k) (Pi.single j 1) i
  let M : Matrix n n S := f t • X.map f
  -- First show f t • Matrix.toLinAlgEquiv' (X.map f) = Matrix.toLinAlgEquiv' M
  have h_smul_eq : (f t) • Matrix.toLinAlgEquiv' (X.map f) = Matrix.toLinAlgEquiv' M := by
    show (f t) • Matrix.toLinAlgEquiv' (X.map f) = Matrix.toLinAlgEquiv' (f t • X.map f)
    exact ((Matrix.toLinAlgEquiv' : Matrix n n S ≃ₐ[S] Module.End S (n → S)).toLinearMap.map_smul (f t) (X.map f)).symm
  rw [h_smul_eq]
  have h_equiv_pow : Matrix.toLinAlgEquiv' (M ^ (k : ℕ)) = (Matrix.toLinAlgEquiv' M) ^ (k : ℕ) := by
    exact (Matrix.toLinAlgEquiv' : Matrix n n S ≃ₐ[S] Module.End S (n → S)).map_pow M k
  rw [← h_equiv_pow]
  -- Now goal: (Matrix.toLinAlgEquiv' (M ^ k)) i j = (Matrix.toLinAlgEquiv' (M ^ k)) (Pi.single j 1) i
  -- Use that (Matrix.toLinAlgEquiv' N) v = N.mulVec v
  rw [Matrix.toLinAlgEquiv'_apply]
  show (M ^ (k : ℕ)) i j = (M ^ (k : ℕ)).mulVec (Pi.single j 1) i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Small explicit functor-of-points package for the root family in
Proposition `prop:lie-recovery`, §3.2.**  Naturality quantifies over every map
between extension algebras; no representability or closedness is stored as a
field. -/
structure RootMatrixOneParameterFamily (R : Type uR) [CommRing R]
    (n : Type uN) [Fintype n] [DecidableEq n] where
  map : ∀ (A : Type uA) [CommRing A] [Algebra R A], A → Matrix.GeneralLinearGroup n A
  map_zero : ∀ (A : Type uA) [CommRing A] [Algebra R A], map A 0 = 1
  map_add : ∀ (A : Type uA) [CommRing A] [Algebra R A] (s t : A),
    map A (s + t) = map A s * map A t
  natural : ∀ (A : Type uA) (B : Type uA) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (t : A),
    ((map A t : Matrix n n A).map f) = (map B (f t) : Matrix n n B)

/-- **Natural additive `GL_n`-valued family after arbitrary scalar extension,
from Proposition `prop:lie-recovery`, §3.2.** -/
noncomputable def rootMatrixOneParameter_natural {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) :
    RootMatrixOneParameterFamily R n := by
  -- For any algebra A over R, we have (X.map (algebraMap R A)) ^ p = 0
  have X_pow_p_map : ∀ (A : Type uA) [CommRing A] [Algebra R A], (X.map (algebraMap R A)) ^ p = 0 := by
    intro A _ _
    rw [← Matrix.map_pow, X_pow_p, Matrix.map_zero]
    simp
  -- Build the structure
  refine ⟨?_, ?_, ?_, ?_⟩
  -- map field
  · intro A _ _ t
    exact rootMatrixExpGL hp (fun i hi => by simpa using! (factorialUnits i hi).map (algebraMap R A))
      (X.map (algebraMap R A)) (X_pow_p_map A) t
  -- map_zero field
  · intro A _ _
    apply Units.ext
    exact rootMatrixExp_zero hp (fun i hi => by simpa using! (factorialUnits i hi).map (algebraMap R A))
      (X.map (algebraMap R A))
  -- map_add field
  · intro A _ _ s t
    apply Units.ext
    exact (rootMatrixExp_add (fun i hi => by simpa using! (factorialUnits i hi).map (algebraMap R A))
      (X.map (algebraMap R A)) (X_pow_p_map A) s t).symm
  -- natural field
  · intro A B _ _ _ _ f t
    ext i j
    -- The coercion from GL to matrix gives rootMatrixExp
    simp only [rootMatrixExpGL]
    let fa : ∀ i < p, IsUnit ((i.factorial : ℕ) : A) := fun i hi =>
      Eq.mp (congrArg IsUnit (map_natCast (algebraMap R A) i.factorial))
        ((factorialUnits i hi).map (algebraMap R A))
    let fb : ∀ i < p, IsUnit ((i.factorial : ℕ) : B) := fun i hi =>
      Eq.mp (congrArg IsUnit (map_natCast (algebraMap R B) i.factorial))
        ((factorialUnits i hi).map (algebraMap R B))
    show (rootMatrixExp p fa (X.map (algebraMap R A)) t).map f i j =
         (rootMatrixExp p fb (X.map (algebraMap R B)) (f t)) i j
    have h := rootMatrixExp_map f.toRingHom fa (X.map (algebraMap R A)) t
    change (rootMatrixExp p fa (X.map (algebraMap R A)) t).map f.toRingHom i j = _
    rw [congr_fun₂ h i j]
    congr 1
    ext r
    simp [AlgHom.commutes]

end MatrixExponential

section Coordinate

variable {R : Type uR} [CommRing R]
variable {n : Type uN} [Fintype n] [DecidableEq n]

/-- **Primitive matrix coordinate required by Proposition
`prop:lie-recovery`, §3.2.**  It records a unit off-diagonal root entry and the
absence of higher-power contamination in that coordinate. -/
structure RootCoordinateData (X : Matrix n n R) (p : ℕ) where
  row : n
  col : n
  offDiagonal : row ≠ col
  rootEntry : IsUnit (X row col)
  higherPowersVanish : ∀ k, 2 ≤ k → k < p → (X ^ k) row col = 0

/-- **Exact primitive-coordinate formula from Proposition
`prop:lie-recovery`, §3.2.** -/
theorem rootMatrixExp_coordinate {p : ℕ} (hp : 2 ≤ p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (D : RootCoordinateData X p) (t : R) :
    rootMatrixExp p factorialUnits X t D.row D.col = t * X D.row D.col := by
  simp [rootMatrixExp, truncatedExp]
  -- The sum is over Fin p; split into i=0, i=1, and i≥2
  have hp1 : 1 < p := by omega
  set f : Fin p → R := fun i => factorialInverseCoefficient factorialUnits i * ((t • Matrix.toLinAlgEquiv' X) ^ (i : ℕ)) (Pi.single D.col 1) D.row with hf_def
  -- Compute f for i=0, i=1, and i≥2
  have h0 : f ⟨0, by omega⟩ = 0 := by
    simp [hf_def, factorialInverseCoefficient_zero (by omega : 0 < p), smul_pow_end, D.offDiagonal]
  have h1 : f ⟨1, by omega⟩ = t * X D.row D.col := by
    simp [hf_def, factorialInverseCoefficient_one (by omega : 1 < p)]
  have h_ge2 : ∀ x : Fin p, (x : ℕ) ≥ 2 → f x = 0 := by
    intro x hx
    simp [hf_def, smul_pow_end]
    -- Need: (Matrix.toLinAlgEquiv' X ^ x) (Pi.single D.col 1) D.row = 0
    -- Use that (Matrix.toLinAlgEquiv' X)^k = Matrix.toLinAlgEquiv' (X^k)
    have h_equiv_pow : (Matrix.toLinAlgEquiv' X) ^ (x : ℕ) = Matrix.toLinAlgEquiv' (X ^ (x : ℕ)) := by
      exact ((Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R)).map_pow X (x : ℕ)).symm
    rw [h_equiv_pow]
    rw [Matrix.toLinAlgEquiv'_apply]
    simp [Matrix.mulVec, dotProduct]
    -- The sum equals (X ^ x) D.row D.col since Pi.single D.col 1 x_1 is the Kronecker delta
    have h_sum : ∑ x_1 : n, (X ^ (x : ℕ)) D.row x_1 * (Pi.single D.col 1 : n → R) x_1 = (X ^ (x : ℕ)) D.row D.col := by
      simp [Pi.single_apply]
    rw [h_sum]
    -- Use D.higherPowersVanish
    have hvanish : (X ^ (x : ℕ)) D.row D.col = 0 := D.higherPowersVanish x hx x.isLt
    rw [hvanish]
    ring
  -- Now combine: sum = f 0 + f 1 + sum_{≥2} = 0 + t * X + 0 = t * X
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ ⟨1, by omega⟩)]
  -- Show the sum over the rest is 0
  have h_rest : ∑ x ∈ Finset.univ \ {⟨1, by omega⟩}, f x = 0 := by
    rw [Finset.sum_eq_zero]
    intro x hx
    simp at hx
    rcases Nat.eq_zero_or_pos x with h | h
    · -- x = 0
      have hx0 : x = ⟨0, by omega⟩ := Fin.ext h
      rw [hx0]
      exact h0
    · -- x > 0, so x ≥ 1; since x ≠ 1, x ≥ 2
      have hx2 : (x : ℕ) ≥ 2 := by
        by_contra hc
        push_neg at hc
        have : (x : ℕ) = 1 := by omega
        exact hx (Fin.ext this)
      exact h_ge2 x hx2
  -- Now combine
  rw [show f ⟨1, hp1⟩ + ∑ x ∈ Finset.univ \ {⟨1, hp1⟩}, f x = t * X D.row D.col by rw [h1, h_rest, add_zero]]

/-- **Parameter recovery, hence pointwise injectivity, in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem rootMatrixExp_injective {p : ℕ} (hp : 2 ≤ p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (D : RootCoordinateData X p) :
    Function.Injective (rootMatrixExp p factorialUnits X) := by
  intro s t hst
  have h1 : rootMatrixExp p factorialUnits X s D.row D.col = s * X D.row D.col :=
    rootMatrixExp_coordinate hp factorialUnits X D s
  have h2 : rootMatrixExp p factorialUnits X t D.row D.col = t * X D.row D.col :=
    rootMatrixExp_coordinate hp factorialUnits X D t
  have h3 : rootMatrixExp p factorialUnits X s D.row D.col = rootMatrixExp p factorialUnits X t D.row D.col :=
    congr_fun₂ hst D.row D.col
  rw [h1, h2] at h3
  exact D.rootEntry.mul_left_inj.mp h3

/-- **Primitive coordinate after arbitrary scalar extension in Proposition
`prop:lie-recovery`, §3.2.** -/
noncomputable def RootCoordinateData.map {S : Type uA} [CommRing S] (f : R →+* S)
    {p : ℕ} {X : Matrix n n R} (D : RootCoordinateData X p) :
    RootCoordinateData (X.map f) p where
  row := D.row
  col := D.col
  offDiagonal := D.offDiagonal
  rootEntry := D.rootEntry.map f
  higherPowersVanish k hk hkp := by rw [← Matrix.map_pow]; simp [D.higherPowersVanish k hk hkp]

/-- **Pointwise parameter recovery over every extension algebra in Proposition
`prop:lie-recovery`, §3.2.** -/
theorem rootMatrixExp_injective_after_map {S : Type uA} [CommRing S] (f : R →+* S)
    {p : ℕ} (hp : 2 ≤ p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (D : RootCoordinateData X p) :
    Function.Injective (rootMatrixExp p (fun i hi => by simpa using! (factorialUnits i hi).map f) (X.map f)) :=
  rootMatrixExp_injective hp _ _ (D.map f)

/-- **Polynomial matrix-coordinate pullback from Proposition
`prop:lie-recovery`, §3.2.** -/
noncomputable def rootMatrixCoordinatePullback {p : ℕ}
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) :
    MvPolynomial (n × n) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval fun ij =>
    ∑ k : Fin p, Polynomial.C (factorialInverseCoefficient factorialUnits k *
      (X ^ (k : ℕ)) ij.1 ij.2) * Polynomial.X ^ (k : ℕ)

/-- **The explicit polynomial pullback represents the actual natural matrix
family in Proposition `prop:lie-recovery`, §3.2.**  For every extension algebra,
parameter, and matrix coordinate, evaluating the pulled-back coordinate gives
the corresponding entry of the natural truncated-exponential family. -/
theorem rootMatrixCoordinatePullback_represents_family {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0)
    (A : Type uA) [CommRing A] [Algebra R A] (t : A) (ij : n × n) :
    Polynomial.eval₂ (algebraMap R A) t
        (rootMatrixCoordinatePullback factorialUnits X (MvPolynomial.X ij)) =
      ((rootMatrixOneParameter_natural hp factorialUnits X X_pow_p).map A t :
        Matrix n n A) ij.1 ij.2 := by
  -- LHS unfolds to a sum; RHS also unfolds to the same sum
  unfold rootMatrixCoordinatePullback
  simp only [MvPolynomial.aeval_X]
  -- Evaluate the polynomial sum
  rw [Polynomial.eval₂_finset_sum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  -- Now unfold rootMatrixOneParameter_natural and rootMatrixExpGL
  unfold rootMatrixOneParameter_natural rootMatrixExpGL
  simp only
  -- Unfold rootMatrixExp and truncatedExp
  unfold rootMatrixExp truncatedExp
  -- Simplify the RHS: (t • Y)^i = t^i • Y^i and apply equiv properties
  let fa : ∀ i < p, IsUnit ((i.factorial : ℕ) : A) := fun i hi => by simpa using! (factorialUnits i hi).map (algebraMap R A)
  have key : ∀ i : Fin p, factorialInverseCoefficient fa i • (t • Matrix.toLinAlgEquiv' (X.map (algebraMap R A))) ^ (i : ℕ) =
      t ^ (i : ℕ) • factorialInverseCoefficient fa i • Matrix.toLinAlgEquiv' ((X.map (algebraMap R A)) ^ (i : ℕ)) := by
    intro i
    rw [smul_pow_end]
    have h1 : (Matrix.toLinAlgEquiv' (X.map (algebraMap R A))) ^ (i : ℕ) = Matrix.toLinAlgEquiv' ((X.map (algebraMap R A)) ^ (i : ℕ)) := by
      symm
      exact (Matrix.toLinAlgEquiv' : Matrix n n A ≃ₐ[A] Module.End A (n → A)).map_pow (X.map (algebraMap R A)) (i : ℕ)
    rw [h1]
    rw [smul_smul, smul_smul]
    ring_nf
  -- Show that (M^k)_{ij} = (toLinAlgEquiv' M)^k (e_j)_i
  have h_pow_apply : ∀ (M : Matrix n n A) (m : ℕ) (i j : n),
      (M ^ m) i j = ((Matrix.toLinAlgEquiv' M) ^ m) (Pi.single j 1) i := by
    intro M m i j
    have h := (Matrix.toLinAlgEquiv' : Matrix n n A ≃ₐ[A] Module.End A (n → A)).map_pow M m
    -- First, (M^m) i j = (Matrix.toLinAlgEquiv' (M^m)) (Pi.single j 1) i
    have step1 : (M ^ m) i j = (Matrix.toLinAlgEquiv' (M ^ m)) (Pi.single j 1) i := by
      rw [Matrix.toLinAlgEquiv'_apply]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [step1]
    have h' : Matrix.toLinAlgEquiv' (M ^ m) = Matrix.toLinAlgEquiv' M ^ m := h
    rw [h']
  -- Rewrite the sum using key
  simp_rw [key]
  -- Distribute Matrix.toLinAlgEquiv'.symm inside the sum on RHS  
  have h_symm_sum : Matrix.toLinAlgEquiv'.symm (∑ x : Fin p, t ^ (x : ℕ) • factorialInverseCoefficient fa x • Matrix.toLinAlgEquiv' ((X.map (algebraMap R A)) ^ (x : ℕ))) = 
    ∑ x : Fin p, Matrix.toLinAlgEquiv'.symm (t ^ (x : ℕ) • factorialInverseCoefficient fa x • Matrix.toLinAlgEquiv' ((X.map (algebraMap R A)) ^ (x : ℕ))) := by
    exact Matrix.toLinAlgEquiv'.symm.map_sum _ _
  rw [h_symm_sum]
  -- Now both sides are sums, need to distribute the indexing
  simp only [Matrix.sum_apply]
  -- Now both sides are sums, apply congr
  apply Finset.sum_congr rfl
  intro k _
  -- Simplify the RHS: distribute symm over smul
  have h3 : Matrix.toLinAlgEquiv'.symm (t ^ (k : ℕ) • factorialInverseCoefficient fa k • Matrix.toLinAlgEquiv' ((X.map (algebraMap R A)) ^ (k : ℕ))) = 
      t ^ (k : ℕ) • factorialInverseCoefficient fa k • (X.map (algebraMap R A)) ^ (k : ℕ) := by
    rw [map_smul, map_smul]
    simp
  rw [h3]
  simp only [Matrix.smul_apply, smul_eq_mul]
  -- Now use h_pow_apply to match the matrix entries
  have h2 : ((X.map (algebraMap R A)) ^ (k : ℕ)) ij.1 ij.2 = 
      ((Matrix.toLinAlgEquiv' (X.map (algebraMap R A))) ^ (k : ℕ)) (Pi.single ij.2 1) ij.1 := 
    h_pow_apply (X.map (algebraMap R A)) (k : ℕ) ij.1 ij.2
  simp_rw [h2]
  -- Now need to show the coefficients match
  have h_coeff : (algebraMap R A) (factorialInverseCoefficient factorialUnits k * ((X ^ (k : ℕ)) ij.1 ij.2)) = 
      factorialInverseCoefficient fa k * ((X.map (algebraMap R A)) ^ (k : ℕ)) ij.1 ij.2 := by
    rw [map_mul]
    congr 1
    · -- Show algebraMap (factorialInverseCoefficient factorialUnits k) = factorialInverseCoefficient fa k
      simp [factorialInverseCoefficient]
      have hu := factorialUnits k k.isLt
      -- fa k k.isLt = Eq.mp _ ((factorialUnits k k.isLt).map (algebraMap R A))
      -- The unit is preserved by Eq.mp
      have h_eq : (fa k k.isLt).unit = ((factorialUnits k k.isLt).map (algebraMap R A)).unit := by
        simp [IsUnit.unit]
      rw [h_eq]
      have hmap : ((factorialUnits k k.isLt).map (algebraMap R A)).unit = 
          Units.map (algebraMap R A) hu.unit := by
        apply Units.ext
        simp
      rw [hmap]
      simp
    · -- Show algebraMap ((X ^ k) ij.1 ij.2) = (X.map (algebraMap R A) ^ k) ij.1 ij.2
      rw [← Matrix.map_pow]
      rfl
  rw [h_coeff]
  rw [h2]
  ring

/-- **Universal determinant invertibility of the actual natural family in
Proposition `prop:lie-recovery`, §3.2.** -/
theorem rootMatrixOneParameter_det_isUnit {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0)
    (A : Type uA) [CommRing A] [Algebra R A] (t : A) :
    IsUnit (Matrix.det
      ((rootMatrixOneParameter_natural hp factorialUnits X X_pow_p).map A t :
        Matrix n n A)) := by
  exact (Matrix.GeneralLinearGroup.det
    ((rootMatrixOneParameter_natural hp factorialUnits X X_pow_p).map A t)).isUnit

/-- **Surjectivity of the polynomial coordinate-ring pullback, the concrete
closed-immersion calculation in Proposition `prop:lie-recovery`, §3.2.** -/
theorem rootMatrixExp_coordinateRing_surjective {p : ℕ} (hp : 2 ≤ p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (D : RootCoordinateData X p) :
    Function.Surjective (rootMatrixCoordinatePullback factorialUnits X) := by
  -- The coefficient (X D.row D.col) is a unit
  have hunit : IsUnit (X D.row D.col) := D.rootEntry
  -- Get the unit
  obtain ⟨u, hu⟩ := hunit
  -- Define a ring homomorphism from Polynomial R to MvPolynomial (n × n) R
  let invU : R := (↑u⁻¹ : Rˣ)
  let g : Polynomial R →ₐ[R] MvPolynomial (n × n) R := Polynomial.aeval (MvPolynomial.C invU * MvPolynomial.X (D.row, D.col))
  -- First compute what g does to X
  have hgX : g Polynomial.X = MvPolynomial.C invU * MvPolynomial.X (D.row, D.col) := Polynomial.aeval_X _
  -- Now compute rootMatrixCoordinatePullback factorialUnits X (MvPolynomial.X (D.row, D.col))
  have h_coord : rootMatrixCoordinatePullback factorialUnits X (MvPolynomial.X (D.row, D.col)) =
      Polynomial.C (X D.row D.col) * Polynomial.X := by
    simp [rootMatrixCoordinatePullback, MvPolynomial.aeval_X]
    -- The sum simplifies because:
    -- k=0: factorialInverseCoefficient 0 = 1, but (X^0) D.row D.col = 1 D.row D.col = 0 (off-diagonal)
    -- k=1: factorialInverseCoefficient 1 = 1, (X^1) D.row D.col = X D.row D.col
    -- k≥2: (X^k) D.row D.col = 0 by higherPowersVanish
    have hp0 : 0 < p := by omega
    have hp1 : 1 < p := by omega
    have h0 : factorialInverseCoefficient factorialUnits (⟨0, hp0⟩ : Fin p) = 1 :=
      factorialInverseCoefficient_zero hp0 factorialUnits
    have h1 : factorialInverseCoefficient factorialUnits (⟨1, hp1⟩ : Fin p) = 1 :=
      factorialInverseCoefficient_one hp1 factorialUnits
    -- Show (X^0) D.row D.col = 0 (off-diagonal of identity) and (X^1) D.row D.col = X D.row D.col
    have hX0 : (X ^ (0 : ℕ)) D.row D.col = 0 := by simp [D.offDiagonal]
    have hX1 : (X ^ (1 : ℕ)) D.row D.col = X D.row D.col := by simp
    -- Show all terms for k ≥ 2 vanish
    have hXk : ∀ k : Fin p, (k : ℕ) ≥ 2 → (X ^ (k : ℕ)) D.row D.col = 0 := by
      intro k hk
      exact D.higherPowersVanish (k : ℕ) hk k.isLt
    -- Show all terms for k ≠ 1 are 0
    have hall : ∀ k : Fin p, k ≠ ⟨1, hp1⟩ →
        Polynomial.C (factorialInverseCoefficient factorialUnits k) *
          Polynomial.C ((X ^ (k : ℕ)) D.row D.col) * Polynomial.X ^ (k : ℕ) = 0 := by
      intro k hk
      by_cases hk0 : (k : ℕ) = 0
      · have hk_eq : k = ⟨0, hp0⟩ := Fin.ext hk0
        simp [hk_eq, h0]
        exact hX0
      · have hk_ne_one : (k : ℕ) ≠ 1 := by
          intro h
          exact hk (Fin.ext h)
        have hk2 : (k : ℕ) ≥ 2 := by omega
        simp [hXk k hk2]
    -- Now simplify the sum using hall
    have key : ∑ k : Fin p, Polynomial.C (factorialInverseCoefficient factorialUnits k) *
          Polynomial.C ((X ^ (k : ℕ)) D.row D.col) * Polynomial.X ^ (k : ℕ) =
        Polynomial.C (factorialInverseCoefficient factorialUnits ⟨1, hp1⟩) *
          Polynomial.C ((X ^ (1 : ℕ)) D.row D.col) * Polynomial.X ^ (1 : ℕ) := by
      apply Finset.sum_eq_single (⟨1, hp1⟩ : Fin p)
      · intro k _ hk_ne
        exact hall k hk_ne
      · simp [h1, hX1]
    rw [key]
    simp [h1, hX1]
  -- Now show that g is a right inverse: rootMatrixCoordinatePullback ∘ g = id
  have hinv : ∀ q : Polynomial R, rootMatrixCoordinatePullback factorialUnits X (g q) = q := by
    intro q
    -- rootMatrixCoordinatePullback is an algebra homomorphism
    -- g q = q.aeval (MvPolynomial.C invU * MvPolynomial.X (D.row, D.col))
    -- So rootMatrixCoordinatePullback (g q) = q.aeval (rootMatrixCoordinatePullback (MvPolynomial.X (D.row, D.col)))
    -- = q.aeval (Polynomial.C (X D.row D.col) * Polynomial.X) by h_coord
    have hgq : g q = Polynomial.aeval (MvPolynomial.C invU * MvPolynomial.X (D.row, D.col)) q := rfl
    rw [hgq]
    -- rootMatrixCoordinatePullback is an algebra homomorphism, so it commutes with aeval
    -- We need: (rootMatrixCoordinatePullback ∘ g) q = q
    -- This is equivalent to showing rootMatrixCoordinatePullback ∘ g = AlgHom.id
    have hcomp : ∀ (r : R), (rootMatrixCoordinatePullback factorialUnits X) (g (Polynomial.C r)) = Polynomial.C r := by
      intro r
      simp [g, AlgHom.commutes]
    have hcompX : (rootMatrixCoordinatePullback factorialUnits X) (g Polynomial.X) = Polynomial.X := by
      simp [g, hgX, (rootMatrixCoordinatePullback factorialUnits X).map_mul]
      rw [h_coord]
      rw [← mul_assoc, ← Polynomial.C_mul]
      rw [← hu]
      rw [show invU * ↑u = 1 by simp [invU]]
      simp
    -- The composition is an algebra homomorphism sending X to X, so it's the identity
    -- Prove by induction
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.aeval_add]
      rw [map_add (rootMatrixCoordinatePullback factorialUnits X)]
      congr 1
      · exact hp rfl
      · exact hq rfl
    | monomial n r =>
      -- monomial n r = C r * X^n
      have heq : Polynomial.monomial n r = Polynomial.C r * Polynomial.X ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
      rw [heq] at hgq ⊢
      rw [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
      show (rootMatrixCoordinatePullback factorialUnits X) (MvPolynomial.C r * (MvPolynomial.C invU * MvPolynomial.X (D.row, D.col)) ^ n) = Polynomial.C r * Polynomial.X ^ n
      rw [map_mul (rootMatrixCoordinatePullback factorialUnits X), map_pow (rootMatrixCoordinatePullback factorialUnits X)]
      -- g (Polynomial.C r) = MvPolynomial.C r
      have hgC : ∀ r : R, g (Polynomial.C r) = MvPolynomial.C r := by
        intro r
        simp [g, Polynomial.aeval_C]
      rw [← hgC r, hcomp]
      rw [← hgX, hcompX]
  exact fun q => ⟨g q, hinv q⟩

/-- **Representation compatibility required by the corrected AE.3
architecture for Proposition `prop:lie-recovery`, §3.2.** -/
def RootMatrixPullbackRepresents
    (family : RootMatrixOneParameterFamily R n)
    (pullback : MvPolynomial (n × n) R →ₐ[R] Polynomial R) : Prop :=
  ∀ (A : Type uA) [CommRing A] [Algebra R A] (t : A) (ij : n × n),
    Polynomial.eval₂ (algebraMap R A) t (pullback (MvPolynomial.X ij)) =
      ((family.map A t : Matrix n n A) ij.1 ij.2)

/-- **Exact affine coordinate-ring criterion used in the corrected AE.3
architecture for Proposition `prop:lie-recovery`, §3.2.**  Both the conclusion
and criterion are indexed by the actual natural family and its representing
pullback. -/
structure RootMatrixAffineClosedImmersionInterface where
  ClosedInMatrix : ∀ {R : Type uR} [CommRing R] {n : Type uN}
    [Fintype n] [DecidableEq n],
    RootMatrixOneParameterFamily.{uR, uN, uA} R n →
      (MvPolynomial (n × n) R →ₐ[R] Polynomial R) → Prop
  of_surjective : ∀ {R : Type uR} [CommRing R] {n : Type uN}
    [Fintype n] [DecidableEq n]
    (family : RootMatrixOneParameterFamily.{uR, uN, uA} R n)
    (pullback : MvPolynomial (n × n) R →ₐ[R] Polynomial R),
    RootMatrixPullbackRepresents family pullback → Function.Surjective pullback →
      ClosedInMatrix family pullback

/-- **Exact determinant-open factorization criterion used in the corrected
AE.3 architecture for Proposition `prop:lie-recovery`, §3.2.** -/
structure RootMatrixOpenFactorizationInterface
    (affine : RootMatrixAffineClosedImmersionInterface) where
  ClosedInGL : ∀ {R : Type uR} [CommRing R] {n : Type uN}
    [Fintype n] [DecidableEq n],
    RootMatrixOneParameterFamily.{uR, uN, uA} R n →
      (MvPolynomial (n × n) R →ₐ[R] Polynomial R) → Prop
  of_factorization : ∀ {R : Type uR} [CommRing R] {n : Type uN}
    [Fintype n] [DecidableEq n]
    (family : RootMatrixOneParameterFamily.{uR, uN, uA} R n)
    (pullback : MvPolynomial (n × n) R →ₐ[R] Polynomial R),
    affine.ClosedInMatrix family pullback →
    (∀ (A : Type uA) [CommRing A] [Algebra R A] (t : A),
      IsUnit (Matrix.det (family.map A t : Matrix n n A))) →
    ClosedInGL family pullback

/-- **Closed additive matrix one-parameter subgroup conclusion for Proposition
`prop:lie-recovery`, §3.2, following the corrected AE.3 architecture.**  The
conclusion names the actual natural family and explicit representing pullback. -/
theorem rootMatrixOneParameter_closedImmersion
    (affine : RootMatrixAffineClosedImmersionInterface)
    (openFactor : RootMatrixOpenFactorizationInterface affine)
    {p : ℕ} (hp : 2 ≤ p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) (D : RootCoordinateData X p) :
    openFactor.ClosedInGL
      (rootMatrixOneParameter_natural (Nat.zero_lt_of_lt hp) factorialUnits X X_pow_p)
      (rootMatrixCoordinatePullback factorialUnits X) := by
  apply openFactor.of_factorization
  · apply affine.of_surjective
    · intro A _ _ t ij
      exact rootMatrixCoordinatePullback_represents_family
        (Nat.zero_lt_of_lt hp) factorialUnits X X_pow_p A t ij
    · exact rootMatrixExp_coordinateRing_surjective hp factorialUnits X D
  · intro A _ _ t
    exact rootMatrixOneParameter_det_isUnit
      (Nat.zero_lt_of_lt hp) factorialUnits X X_pow_p A t

end Coordinate

end VasiuICM

#print axioms VasiuICM.rootMatrixExp_add
#print axioms VasiuICM.rootMatrixExp_injective
#print axioms VasiuICM.rootMatrixExp_coordinateRing_surjective
#print axioms VasiuICM.rootMatrixCoordinatePullback_represents_family
#print axioms VasiuICM.rootMatrixOneParameter_det_isUnit
#print axioms VasiuICM.rootMatrixOneParameter_closedImmersion
