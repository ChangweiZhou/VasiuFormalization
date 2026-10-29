import RequestProject.Concrete.AffineGroupHopf
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# The coordinate algebra of the general linear group

For a finite index type `n` and a commutative base ring `k`, this file
constructs

```text
k[GL_n] = k[x_ij, det(x)⁻¹]
```

as the localization of the multivariate polynomial algebra in the entries of
the universal matrix.  It then proves the representing universal property:
`k`-algebra maps from `k[GL_n]` to a `k`-algebra `A` are equivalent to
invertible `n × n` matrices over `A`.

This is the affine-scheme carrier needed before the coordinate algebra is
equipped with its Hopf structure.  In particular, no abstract group and no
caller-supplied representability predicate occurs here.
-/

namespace VasiuICM

universe uι uk uA uB

namespace GeneralLinearCoordinate

variable (n : Type uι) [Fintype n] [DecidableEq n]
variable (k : Type uk) [CommRing k]

/-- The polynomial coordinate algebra of all `n × n` matrices. -/
abbrev MatrixPolynomial : Type max uι uk := MvPolynomial (n × n) k

/-- The universal `n × n` matrix of coordinate functions. -/
noncomputable def universalMatrix : Matrix n n (MatrixPolynomial n k) :=
  Matrix.mvPolynomialX n n k

/-- The determinant of the universal matrix. -/
noncomputable def universalDeterminant : MatrixPolynomial n k :=
  Matrix.det (universalMatrix n k)

/-- The coordinate algebra `k[GL_n] = k[x_ij, det(x)⁻¹]`.

This is a named definition, rather than an abbreviation, so downstream tensor
products and Hopf maps do not repeatedly unfold the full localization type
during typeclass search. -/
noncomputable def Coordinate : Type max uι uk :=
  Localization.Away (universalDeterminant n k)

noncomputable instance coordinateCommRing : CommRing (Coordinate n k) :=
  inferInstanceAs (CommRing (Localization.Away (universalDeterminant n k)))

noncomputable instance coordinateAlgebraPolynomial :
    Algebra (MatrixPolynomial n k) (Coordinate n k) :=
  inferInstanceAs (Algebra (MatrixPolynomial n k)
    (Localization.Away (universalDeterminant n k)))

noncomputable instance coordinateAway :
    IsLocalization.Away (universalDeterminant n k) (Coordinate n k) :=
  inferInstanceAs (IsLocalization.Away (universalDeterminant n k)
    (Localization.Away (universalDeterminant n k)))

noncomputable instance coordinateAlgebra : Algebra k (Coordinate n k) :=
  inferInstanceAs (Algebra k (Localization.Away (universalDeterminant n k)))

noncomputable instance coordinateScalarTower :
    IsScalarTower k (MatrixPolynomial n k) (Coordinate n k) :=
  inferInstanceAs (IsScalarTower k (MatrixPolynomial n k)
    (Localization.Away (universalDeterminant n k)))

noncomputable instance coordinateFiniteType : Algebra.FiniteType k (Coordinate n k) :=
  inferInstanceAs (Algebra.FiniteType k
    (Localization.Away (universalDeterminant n k)))

/-- `k[GL_n]` is a finitely generated `k`-algebra. -/
theorem coordinate_finiteType : Algebra.FiniteType k (Coordinate n k) :=
  coordinateFiniteType n k

/-- Two ring maps out of an away localization are equal on all localized
elements once they agree on the source ring. -/
theorem away_ext_apply {A : Type uA} [CommSemiring A] (f : A)
    {B : Type uB} [Semiring B] (u v : Localization.Away f →+* B)
    (h : ∀ a : A, u (algebraMap A (Localization.Away f) a) =
      v (algebraMap A (Localization.Away f) a)) :
    ∀ x : Localization.Away f, u x = v x := by
  intro x
  have huv : u = v := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext a
    exact h a
  rw [huv]

/-- Two ring maps out of `k[GL_n]` are equal on every coordinate once they
agree on the polynomial matrix-coordinate subalgebra. -/
theorem coordinate_ext_apply {B : Type uB} [Semiring B]
    (u v : Coordinate n k →+* B)
    (h : ∀ p : MatrixPolynomial n k,
      u (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) =
        v (algebraMap (MatrixPolynomial n k) (Coordinate n k) p)) :
    ∀ x : Coordinate n k, u x = v x :=
  away_ext_apply (universalDeterminant n k) u v h

/-- A variant of `coordinate_ext_apply` that compares two maps through a common
polynomial-coordinate evaluation function. -/
theorem coordinate_ext_apply_of_eval {B : Type uB} [Semiring B]
    (u v : Coordinate n k →+* B) (eval : MatrixPolynomial n k → B)
    (hu : ∀ p : MatrixPolynomial n k,
      u (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) = eval p)
    (hv : ∀ p : MatrixPolynomial n k,
      v (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) = eval p) :
    ∀ x : Coordinate n k, u x = v x :=
  coordinate_ext_apply n k u v (fun p => (hu p).trans (hv p).symm)

/-- Algebra-map version of `coordinate_ext_apply_of_eval`. -/
theorem coordinate_algHom_ext_apply_of_eval {A : Type uA} [CommSemiring A]
    [Algebra k A] (u v : Coordinate n k →ₐ[k] A)
    (eval : MatrixPolynomial n k → A)
    (hu : ∀ p : MatrixPolynomial n k,
      u (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) = eval p)
    (hv : ∀ p : MatrixPolynomial n k,
      v (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) = eval p) :
    ∀ x : Coordinate n k, u x = v x :=
  coordinate_ext_apply_of_eval n k u.toRingHom v.toRingHom eval hu hv

/-- Algebra-map version of `coordinate_ext_apply_of_eval` with separately named
left and right polynomial evaluations. -/
theorem coordinate_algHom_ext_apply_of_eval_eq {A : Type uA} [CommSemiring A]
    [Algebra k A] (u v : Coordinate n k →ₐ[k] A)
    (leftEval rightEval : MatrixPolynomial n k → A)
    (hu : ∀ p : MatrixPolynomial n k,
      u (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) = leftEval p)
    (hpoly : ∀ p : MatrixPolynomial n k, leftEval p = rightEval p)
    (hv : ∀ p : MatrixPolynomial n k,
      v (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) = rightEval p) :
    ∀ x : Coordinate n k, u x = v x :=
  coordinate_algHom_ext_apply_of_eval n k u v rightEval
    (fun p => (hu p).trans (hpoly p)) hv

/-- Equality form of `coordinate_algHom_ext_apply_of_eval_eq`. -/
theorem coordinate_algHom_ext_of_eval_eq {A : Type uA} [CommSemiring A]
    [Algebra k A] (u v : Coordinate n k →ₐ[k] A)
    (leftEval rightEval : MatrixPolynomial n k → A)
    (hu : ∀ p : MatrixPolynomial n k,
      u (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) = leftEval p)
    (hpoly : ∀ p : MatrixPolynomial n k, leftEval p = rightEval p)
    (hv : ∀ p : MatrixPolynomial n k,
      v (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) = rightEval p) :
    u = v := by
  ext x
  exact coordinate_algHom_ext_apply_of_eval_eq n k u v leftEval rightEval
    hu hpoly hv x

/-- Equality form of `coordinate_ext_apply` for algebra maps. -/
theorem coordinate_algHom_ext_of_polynomial_eq {A : Type uA} [CommSemiring A]
    [Algebra k A] (u v : Coordinate n k →ₐ[k] A)
    (h : ∀ p : MatrixPolynomial n k,
      u (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) =
        v (algebraMap (MatrixPolynomial n k) (Coordinate n k) p)) :
    u = v := by
  ext x
  exact coordinate_ext_apply n k u.toRingHom v.toRingHom h x

/-- The `(i,j)` coordinate function in `k[GL_n]`. -/
noncomputable def entry (i j : n) : Coordinate n k :=
  algebraMap (MatrixPolynomial n k) (Coordinate n k) (MvPolynomial.X (i, j))

section Points

variable {A : Type uA} [CommRing A] [Algebra k A]

/-- Evaluation of polynomial matrix coordinates at an invertible matrix. -/
noncomputable def polynomialEval (g : Matrix.GeneralLinearGroup n A) :
    MatrixPolynomial n k →ₐ[k] A :=
  MvPolynomial.aeval fun ij => g ij.1 ij.2

@[simp]
theorem polynomialEval_X (g : Matrix.GeneralLinearGroup n A) (i j : n) :
    polynomialEval n k g (MvPolynomial.X (i, j)) = g i j := by
  simp [polynomialEval]

/-- Evaluation carries the universal determinant to the determinant of the
given invertible matrix. -/
theorem polynomialEval_universalDeterminant (g : Matrix.GeneralLinearGroup n A) :
    polynomialEval n k g (universalDeterminant n k) =
      Matrix.det (g : Matrix n n A) := by
  calc
    polynomialEval n k g (universalDeterminant n k) =
        Matrix.det ((polynomialEval n k g).mapMatrix (universalMatrix n k)) := by
          exact RingHom.map_det (polynomialEval n k g).toRingHom
            (universalMatrix n k)
    _ = Matrix.det (g : Matrix n n A) := by
      change Matrix.det ((MvPolynomial.aeval fun ij : n × n => g ij.1 ij.2).mapMatrix
        (Matrix.mvPolynomialX n n k)) = Matrix.det (g : Matrix n n A)
      rw [Matrix.mvPolynomialX_mapMatrix_aeval]

/-- The determinant inverted in `k[GL_n]` evaluates to a unit at every
invertible matrix. -/
theorem polynomialEval_universalDeterminant_isUnit
    (g : Matrix.GeneralLinearGroup n A) :
    IsUnit (polynomialEval n k g (universalDeterminant n k)) := by
  rw [polynomialEval_universalDeterminant]
  exact (Matrix.GeneralLinearGroup.det g).isUnit

/-- The underlying localization lift used to evaluate `k[GL_n]`. -/
noncomputable def pointOfMatrixRingHom (g : Matrix.GeneralLinearGroup n A) :
    Coordinate n k →+* A :=
  IsLocalization.Away.lift (universalDeterminant n k)
    (polynomialEval_universalDeterminant_isUnit n k g)

/-- Evaluation of `k[GL_n]` at an invertible matrix.  The localization lift is
available because the universal determinant evaluates to a unit. -/
noncomputable def pointOfMatrix (g : Matrix.GeneralLinearGroup n A) :
    Coordinate n k →ₐ[k] A where
  toRingHom := pointOfMatrixRingHom n k g
  commutes' := by
    intro r
    change pointOfMatrixRingHom n k g (algebraMap k (Coordinate n k) r) =
      algebraMap k A r
    rw [show algebraMap k (Coordinate n k) r =
        algebraMap (MatrixPolynomial n k) (Coordinate n k) (MvPolynomial.C r) by
      exact (IsScalarTower.algebraMap_apply k (MatrixPolynomial n k)
        (Coordinate n k) r).symm]
    rw [pointOfMatrixRingHom, IsLocalization.Away.lift_eq]
    exact (polynomialEval n k g).commutes r

@[simp]
theorem pointOfMatrix_algebraMap (g : Matrix.GeneralLinearGroup n A)
    (p : MatrixPolynomial n k) :
    pointOfMatrix n k g
        (algebraMap (MatrixPolynomial n k) (Coordinate n k) p) =
      polynomialEval n k g p := by
  exact IsLocalization.Away.lift_eq
    (universalDeterminant n k)
    (polynomialEval_universalDeterminant_isUnit n k g) p

@[simp]
theorem pointOfMatrix_entry (g : Matrix.GeneralLinearGroup n A) (i j : n) :
    pointOfMatrix n k g (entry n k i j) = g i j := by
  rw [entry, pointOfMatrix_algebraMap, polynomialEval_X]

/-- The matrix obtained by evaluating the coordinate functions at a point of
`Spec k[GL_n]`. -/
noncomputable def matrixOfPoint (f : Coordinate n k →ₐ[k] A) : Matrix n n A :=
  fun i j => f (entry n k i j)

/-- The determinant of the matrix attached to a point is the value of the
universal determinant. -/
theorem det_matrixOfPoint (f : Coordinate n k →ₐ[k] A) :
    Matrix.det (matrixOfPoint n k f) =
      f (algebraMap (MatrixPolynomial n k) (Coordinate n k)
        (universalDeterminant n k)) := by
  have h := RingHom.map_det
    (f.toRingHom.comp (algebraMap (MatrixPolynomial n k) (Coordinate n k)))
    (universalMatrix n k)
  exact h.symm

/-- A point of `Spec k[GL_n]` determines an actual invertible matrix. -/
noncomputable def matrixUnitOfPoint (f : Coordinate n k →ₐ[k] A) :
    Matrix.GeneralLinearGroup n A :=
  Matrix.GeneralLinearGroup.mk'' (matrixOfPoint n k f) <| by
    rw [det_matrixOfPoint]
    exact IsUnit.map f.toRingHom
      (IsLocalization.Away.algebraMap_isUnit (universalDeterminant n k))

@[simp]
theorem matrixUnitOfPoint_apply (f : Coordinate n k →ₐ[k] A) (i j : n) :
    matrixUnitOfPoint n k f i j = f (entry n k i j) := by
  rfl

/-- Evaluating at the matrix recovered from a point returns the original
point. -/
theorem pointOfMatrix_matrixUnitOfPoint (f : Coordinate n k →ₐ[k] A) :
    pointOfMatrix n k (matrixUnitOfPoint n k f) = f := by
  apply IsLocalization.algHom_ext (Submonoid.powers (universalDeterminant n k))
  apply MvPolynomial.algHom_ext
  intro i
  change pointOfMatrix n k (matrixUnitOfPoint n k f)
      (algebraMap (MatrixPolynomial n k) (Coordinate n k) (MvPolynomial.X i)) =
    f (algebraMap (MatrixPolynomial n k) (Coordinate n k) (MvPolynomial.X i))
  rw [pointOfMatrix_algebraMap, polynomialEval_X]
  rfl

/-- Recovering a matrix from its evaluation point returns the original
invertible matrix. -/
theorem matrixUnitOfPoint_pointOfMatrix (g : Matrix.GeneralLinearGroup n A) :
    matrixUnitOfPoint n k (pointOfMatrix n k g) = g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp

/-- **The representing universal property of `k[GL_n]`.** -/
noncomputable def pointsEquiv :
    (Coordinate n k →ₐ[k] A) ≃ Matrix.GeneralLinearGroup n A where
  toFun := matrixUnitOfPoint n k
  invFun := pointOfMatrix n k
  left_inv := pointOfMatrix_matrixUnitOfPoint n k
  right_inv := matrixUnitOfPoint_pointOfMatrix n k

end Points

/-! ### Naturality in the test algebra -/

section Naturality

variable {A : Type uA} [CommRing A] [Algebra k A]
variable {B : Type uB} [CommRing B] [Algebra k B]

/-- The represented point equivalence commutes with extension of scalars in
the test algebra. -/
theorem matrixUnitOfPoint_comp (φ : A →ₐ[k] B) (f : Coordinate n k →ₐ[k] A) :
    matrixUnitOfPoint n k (φ.comp f) =
      Matrix.GeneralLinearGroup.map φ.toRingHom (matrixUnitOfPoint n k f) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

end Naturality

end GeneralLinearCoordinate

end VasiuICM

#print axioms VasiuICM.GeneralLinearCoordinate.coordinate_finiteType
#print axioms VasiuICM.GeneralLinearCoordinate.pointsEquiv
#print axioms VasiuICM.GeneralLinearCoordinate.matrixUnitOfPoint_comp
