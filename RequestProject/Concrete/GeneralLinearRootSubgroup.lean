import RequestProject.Concrete.AdditiveGroupHopf
import RequestProject.Concrete.AffineClosedSubgroup
import RequestProject.Concrete.GeneralLinearHopf
import RequestProject.Verified.RootMatrixOneParameter

/-!
# Truncated-exponential root families in the represented general linear group

The earlier matrix calculation produced a polynomial matrix family and proved
surjectivity on the ambient polynomial matrix coordinates.  This file lifts
that family through the determinant localization defining the actual
coordinate algebra `R[GL_n]`.  Under the primitive-coordinate hypothesis, the
resulting map `R[GL_n] → R[T]` is surjective, which is the affine closed-
immersion criterion rather than a caller-supplied interface.
-/

namespace VasiuICM

universe uR uN

namespace GeneralLinearRootSubgroup

open scoped TensorProduct
open GeneralLinearCoordinate

variable {R : Type uR} [CommRing R]
variable {n : Type uN} [Fintype n] [DecidableEq n]

/-- The universal polynomial-valued point of the truncated-exponential root
family. -/
noncomputable def universalRootMatrix {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) :
    Matrix.GeneralLinearGroup n (Polynomial R) :=
  (rootMatrixOneParameter_natural hp factorialUnits X X_pow_p).map
    (Polynomial R) Polynomial.X

/-- **The actual coordinate pullback of the root family through represented
`GL_n`.**  Determinant invertibility is discharged by the universal
polynomial-valued invertible matrix. -/
noncomputable def coordinatePullback {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) :
    Coordinate n R →ₐ[R] Polynomial R :=
  pointOfMatrix n R (universalRootMatrix hp factorialUnits X X_pow_p)

/-- The coordinate pullback depends on the root matrix, not on the particular
proof of its nilpotence.  This congruence lemma permits dependent transports
between independently constructed Chevalley-string packages. -/
theorem coordinatePullback_congr {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    {X Y : Matrix n n R} (hXY : X = Y)
    (hX : X ^ p = 0) (hY : Y ^ p = 0) :
    coordinatePullback hp factorialUnits X hX =
      coordinatePullback hp factorialUnits Y hY := by
  subst Y
  rfl

/-- The localized coordinate pullback evaluates each matrix entry at the
corresponding truncated-exponential polynomial. -/
@[simp]
theorem coordinatePullback_entry {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) (i j : n) :
    coordinatePullback hp factorialUnits X X_pow_p (entry n R i j) =
      rootMatrixCoordinatePullback factorialUnits X
        (MvPolynomial.X (i, j)) := by
  rw [coordinatePullback, pointOfMatrix_entry]
  have h := rootMatrixCoordinatePullback_represents_family hp factorialUnits X
    X_pow_p (Polynomial R) Polynomial.X (i, j)
  simpa [universalRootMatrix] using! h.symm

/-- Restriction of the actual `GL_n` pullback to polynomial matrix
coordinates. -/
noncomputable def matrixCoordinatePullback {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) :
    MatrixPolynomial n R →ₐ[R] Polynomial R :=
  (coordinatePullback hp factorialUnits X X_pow_p).comp
    (IsScalarTower.toAlgHom R (MatrixPolynomial n R) (Coordinate n R))

/-- The newly constructed pullback restricts to the previously verified
explicit multivariate-polynomial formula. -/
theorem matrixCoordinatePullback_eq {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) :
    matrixCoordinatePullback hp factorialUnits X X_pow_p =
      rootMatrixCoordinatePullback factorialUnits X := by
  apply MvPolynomial.algHom_ext
  intro ij
  rw [matrixCoordinatePullback, AlgHom.comp_apply,
    IsScalarTower.toAlgHom_apply]
  change coordinatePullback hp factorialUnits X X_pow_p
      (entry n R ij.1 ij.2) = _
  exact coordinatePullback_entry hp factorialUnits X X_pow_p ij.1 ij.2

/-- **Primitive root coordinates give an actual affine closed immersion into
represented `GL_n`: the coordinate-ring morphism is surjective.** -/
theorem coordinatePullback_surjective {p : ℕ} (hp : 2 ≤ p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0)
    (D : RootCoordinateData X p) :
    Function.Surjective
      (coordinatePullback (Nat.zero_lt_of_lt hp) factorialUnits X X_pow_p) := by
  intro q
  obtain ⟨P, hP⟩ := rootMatrixExp_coordinateRing_surjective hp
    factorialUnits X D q
  refine ⟨algebraMap (MatrixPolynomial n R) (Coordinate n R) P, ?_⟩
  have hrestrict := AlgHom.congr_fun
    (matrixCoordinatePullback_eq (Nat.zero_lt_of_lt hp)
      factorialUnits X X_pow_p) P
  exact hrestrict.trans hP

/-! ## Compatibility with the two Hopf structures -/

/-- The root pullback preserves the identity sections. -/
theorem coordinatePullback_counit {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) :
    (AdditiveGroupCoordinate.counitAlgHom R).comp
        (coordinatePullback hp factorialUnits X X_pow_p) =
      GeneralLinearCoordinate.counitAlgHom n R := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [AlgHom.comp_apply, coordinatePullback_entry]
  have h := rootMatrixCoordinatePullback_represents_family hp factorialUnits X
    X_pow_p R 0 (i, j)
  rw [(rootMatrixOneParameter_natural hp factorialUnits X X_pow_p).map_zero R]
    at h
  simpa [AdditiveGroupCoordinate.counitAlgHom,
    GeneralLinearCoordinate.counitAlgHom_entry,
    Polynomial.coeff_zero_eq_eval_zero,
    Matrix.one_apply] using h

/-- The root pullback carries matrix multiplication to addition of the root
parameter, hence preserves comultiplication. -/
theorem coordinatePullback_comul {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) :
    (Algebra.TensorProduct.map
        (coordinatePullback hp factorialUnits X X_pow_p)
        (coordinatePullback hp factorialUnits X X_pow_p)).comp
        (GeneralLinearCoordinate.comulAlgHom n R) =
      (AdditiveGroupCoordinate.comulAlgHom R).comp
        (coordinatePullback hp factorialUnits X X_pow_p) := by
  let F := rootMatrixOneParameter_natural hp factorialUnits X X_pow_p
  let A := Polynomial R ⊗[R] Polynomial R
  let tL : A := Polynomial.X ⊗ₜ[R] (1 : Polynomial R)
  let tR : A := (1 : Polynomial R) ⊗ₜ[R] Polynomial.X
  have hleft (i j : n) :
      coordinatePullback hp factorialUnits X X_pow_p (entry n R i j) ⊗ₜ[R]
          (1 : Polynomial R) =
        (F.map A tL : Matrix n n A) i j := by
    rw [coordinatePullback, pointOfMatrix_entry]
    have h := congrFun₂
      (F.natural (Polynomial R) A
        Algebra.TensorProduct.includeLeft Polynomial.X) i j
    exact h
  have hright (i j : n) :
      (1 : Polynomial R) ⊗ₜ[R]
          coordinatePullback hp factorialUnits X X_pow_p (entry n R i j) =
        (F.map A tR : Matrix n n A) i j := by
    rw [coordinatePullback, pointOfMatrix_entry]
    have h := congrFun₂
      (F.natural (Polynomial R) A
        Algebra.TensorProduct.includeRight Polynomial.X) i j
    exact h
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  simp only [AlgHom.comp_apply, GeneralLinearCoordinate.comulAlgHom_entry,
    map_sum, Algebra.TensorProduct.map_tmul]
  calc
    ∑ x, coordinatePullback hp factorialUnits X X_pow_p (entry n R i x) ⊗ₜ[R]
          coordinatePullback hp factorialUnits X X_pow_p (entry n R x j) =
        ∑ x,
          (coordinatePullback hp factorialUnits X X_pow_p (entry n R i x) ⊗ₜ[R]
              (1 : Polynomial R)) *
            ((1 : Polynomial R) ⊗ₜ[R]
              coordinatePullback hp factorialUnits X X_pow_p (entry n R x j)) := by
          apply Finset.sum_congr rfl
          intro x _
          simp [Algebra.TensorProduct.tmul_mul_tmul]
    _ = ∑ x, (F.map A tL : Matrix n n A) i x *
          (F.map A tR : Matrix n n A) x j := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hleft, hright]
    _ = ((F.map A tL : Matrix n n A) * (F.map A tR : Matrix n n A)) i j := by
          rw [Matrix.mul_apply]
    _ = (F.map A (tL + tR) : Matrix n n A) i j := by
          change (F.map A tL * F.map A tR : Matrix.GeneralLinearGroup n A) i j = _
          rw [← F.map_add]
    _ = AdditiveGroupCoordinate.comulAlgHom R
          (coordinatePullback hp factorialUnits X X_pow_p (entry n R i j)) := by
          rw [coordinatePullback_entry]
          have h := rootMatrixCoordinatePullback_represents_family hp
            factorialUnits X X_pow_p A (tL + tR) (i, j)
          simpa [AdditiveGroupCoordinate.comulAlgHom, F, tL, tR] using! h.symm

/-- **The truncated exponential is an actual morphism of represented affine
groups `𝔾ₐ → GL_n`.** -/
noncomputable def hom {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0) :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup n R) :=
  BialgHom.ofAlgHom (coordinatePullback hp factorialUnits X X_pow_p)
    (coordinatePullback_counit hp factorialUnits X X_pow_p)
    (coordinatePullback_comul hp factorialUnits X X_pow_p)

@[simp]
theorem hom_apply {p : ℕ} (hp : 0 < p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0)
    (f : Coordinate n R) :
    hom hp factorialUnits X X_pow_p f =
      coordinatePullback hp factorialUnits X X_pow_p f := rfl

/-- Under a primitive root coordinate, the represented group morphism is a
closed immersion in the affine sense: its coordinate map is surjective. -/
theorem hom_surjective {p : ℕ} (hp : 2 ≤ p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0)
    (D : RootCoordinateData X p) :
    Function.Surjective (hom (Nat.zero_lt_of_lt hp) factorialUnits X X_pow_p) :=
  coordinatePullback_surjective hp factorialUnits X X_pow_p D

/-- **The image of a primitive truncated-exponential root morphism as an
actual closed subgroup of represented `GL_n`.** -/
noncomputable def closedSubgroup {p : ℕ} (hp : 2 ≤ p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0)
    (D : RootCoordinateData X p) :
    (GeneralLinearCoordinate.affineGroup n R).ClosedSubgroup where
  ideal := HopfIdeal.kerOfSurjective
    (hom (Nat.zero_lt_of_lt hp) factorialUnits X X_pow_p)
    (hom_surjective hp factorialUnits X X_pow_p D)

@[simp]
theorem closedSubgroup_ideal {p : ℕ} (hp : 2 ≤ p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0)
    (D : RootCoordinateData X p) :
    (closedSubgroup hp factorialUnits X X_pow_p D).ideal.toIdeal =
      RingHom.ker
        (coordinatePullback (Nat.zero_lt_of_lt hp)
          factorialUnits X X_pow_p).toRingHom := rfl

/-- The coordinate algebra of the closed root subgroup is the expected
polynomial algebra `R[T]`, by the first isomorphism theorem. -/
noncomputable def coordinateQuotientEquiv {p : ℕ} (hp : 2 ≤ p)
    (factorialUnits : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Matrix n n R) (X_pow_p : X ^ p = 0)
    (D : RootCoordinateData X p) :
    (Coordinate n R ⧸ RingHom.ker
        (coordinatePullback (Nat.zero_lt_of_lt hp)
          factorialUnits X X_pow_p).toRingHom) ≃ₐ[R] Polynomial R :=
  (Ideal.quotientEquivAlgOfEq R (by ext x; exact Iff.rfl)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (hom_surjective hp factorialUnits X X_pow_p D))

end GeneralLinearRootSubgroup

end VasiuICM
