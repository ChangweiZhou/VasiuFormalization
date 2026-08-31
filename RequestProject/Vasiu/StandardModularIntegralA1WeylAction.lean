import RequestProject.Vasiu.StandardModularIntegralA1RootDatum

/-!
# The integral Weyl action on the standard modular `A₁` torus

The reduced lattice root datum and the represented opposite roots must encode
the same Weyl action before they can enter a source-faithful SGA 3
reductivity argument.  This module constructs the Weyl representative

`xα(1) x-α(-1) xα(1)`

as an actual point of represented `GL₂`, constructs actual points of the
represented rank-two diagonal torus, and proves that conjugation realizes the
Mathlib root-datum reflection on every cocharacter.  It also proves the
contravariant character formula on the actual torus coordinate algebra and
that the same Weyl point conjugates each represented root subgroup to the
opposite root subgroup with the standard Chevalley sign.

These are integral root-datum compatibility theorems.  They do not assert
reductivity, unramifiedness, or hyperspeciality.
-/

namespace VasiuICM
namespace StandardModularIntegralA1WeylAction

open StandardModularIntegralA1RootDatum

/-- Coordinate transposition on the rank-two character or cocharacter
lattice. -/
def swapCoordinates (x : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => x (Equiv.swap (0 : Fin 2) 1 i)

/-- The positive-root reflection on the full character lattice is coordinate
transposition. -/
theorem standardRootDatum_reflection_zero_apply
    (x : CharacterLattice) :
    standardRootDatum.reflection 0 x = swapCoordinates x := by
  funext i
  fin_cases i <;>
    simp [RootPairing.reflection, Module.reflection_apply,
      characterCocharacterPairing_apply, standardRootDatum,
      rootEmbedding, corootEmbedding, signedRoot, positiveRoot,
      swapCoordinates]

/-- The positive-root coreflection on the full cocharacter lattice is the
same coordinate transposition. -/
theorem standardRootDatum_coreflection_zero_apply
    (x : CocharacterLattice) :
    standardRootDatum.coreflection 0 x = swapCoordinates x := by
  funext i
  fin_cases i <;>
    simp [RootPairing.coreflection, Module.reflection_apply,
      characterCocharacterPairing_apply, standardRootDatum,
      rootEmbedding, corootEmbedding, signedRoot, positiveRoot,
      swapCoordinates]

section Matrices

variable {A : Type} [CommRing A]

/-- The Weyl representative built from the two opposite standard roots. -/
noncomputable def rootBuiltWeylPointMatrix :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  StandardModularIntegralA1.upperPointMatrix (1 : A) *
    StandardModularIntegralA1.lowerPointMatrix (-1 : A) *
      StandardModularIntegralA1.upperPointMatrix (1 : A)

/-- The explicit matrix of the root-built Weyl representative. -/
noncomputable def weylPointMatrix :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk''
    !![(0 : A), 1; -1, 0] (by
      rw [Matrix.det_fin_two]
      simp)

/-- The explicit inverse matrix of the root-built Weyl representative. -/
noncomputable def weylPointMatrixInv :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk''
    !![(0 : A), -1; 1, 0] (by
      rw [Matrix.det_fin_two]
      simp)

/-- A cocharacter of the represented diagonal torus, evaluated at a unit. -/
noncomputable def diagonalCocharacterPointMatrix
    (x : CocharacterLattice) (t : Aˣ) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk''
    !![((t ^ x 0 : Aˣ) : A), 0;
       0, ((t ^ x 1 : Aˣ) : A)] (by
      rw [Matrix.det_fin_two]
      simp)

theorem rootBuiltWeylPointMatrix_entries (i j : Fin 2) :
    (rootBuiltWeylPointMatrix (A := A) : Matrix (Fin 2) (Fin 2) A) i j =
      !![(0 : A), 1; -1, 0] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [rootBuiltWeylPointMatrix,
      StandardModularIntegralA1.upperPointMatrix,
      StandardModularIntegralA1.lowerPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem rootBuiltWeylPointMatrix_eq_weylPointMatrix :
    rootBuiltWeylPointMatrix (A := A) = weylPointMatrix (A := A) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  exact rootBuiltWeylPointMatrix_entries i j

theorem weylPointMatrix_mul_weylPointMatrixInv :
    weylPointMatrix (A := A) * weylPointMatrixInv (A := A) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [weylPointMatrix, weylPointMatrixInv,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem rootBuiltWeylPointMatrix_inv :
    (rootBuiltWeylPointMatrix (A := A))⁻¹ = weylPointMatrixInv (A := A) := by
  rw [rootBuiltWeylPointMatrix_eq_weylPointMatrix]
  exact inv_eq_of_mul_eq_one_right weylPointMatrix_mul_weylPointMatrixInv

/-- At the ordinary matrix level, conjugation by the root-built Weyl element
realizes the positive-root coreflection on every cocharacter. -/
theorem rootBuiltWeyl_conjugates_diagonalCocharacter
    (x : CocharacterLattice) (t : Aˣ) :
    rootBuiltWeylPointMatrix (A := A) *
        diagonalCocharacterPointMatrix x t *
          (rootBuiltWeylPointMatrix (A := A))⁻¹ =
      diagonalCocharacterPointMatrix
        (standardRootDatum.coreflection 0 x) t := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [standardRootDatum_coreflection_zero_apply]
  rw [rootBuiltWeylPointMatrix_inv,
    rootBuiltWeylPointMatrix_eq_weylPointMatrix]
  fin_cases i <;> fin_cases j <;>
    simp [weylPointMatrix, weylPointMatrixInv,
      diagonalCocharacterPointMatrix, Matrix.mul_apply,
      Fin.sum_univ_two, swapCoordinates]

/-- Conjugation by the root-built Weyl matrix sends the positive root point
to the negative root point with the standard Chevalley sign. -/
theorem rootBuiltWeyl_conjugates_upperPointMatrix (x : A) :
    rootBuiltWeylPointMatrix (A := A) *
        StandardModularIntegralA1.upperPointMatrix x *
          (rootBuiltWeylPointMatrix (A := A))⁻¹ =
      StandardModularIntegralA1.lowerPointMatrix (-x) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [rootBuiltWeylPointMatrix_inv,
    rootBuiltWeylPointMatrix_eq_weylPointMatrix]
  fin_cases i <;> fin_cases j <;>
    simp [weylPointMatrix, weylPointMatrixInv,
      StandardModularIntegralA1.upperPointMatrix,
      StandardModularIntegralA1.lowerPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by the root-built Weyl matrix sends the negative root point
to the positive root point with the standard Chevalley sign. -/
theorem rootBuiltWeyl_conjugates_lowerPointMatrix (x : A) :
    rootBuiltWeylPointMatrix (A := A) *
        StandardModularIntegralA1.lowerPointMatrix x *
          (rootBuiltWeylPointMatrix (A := A))⁻¹ =
      StandardModularIntegralA1.upperPointMatrix (-x) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [rootBuiltWeylPointMatrix_inv,
    rootBuiltWeylPointMatrix_eq_weylPointMatrix]
  fin_cases i <;> fin_cases j <;>
    simp [weylPointMatrix, weylPointMatrixInv,
      StandardModularIntegralA1.upperPointMatrix,
      StandardModularIntegralA1.lowerPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]

end Matrices

section TorusPoints

variable (R : Type) [CommRing R]
variable {A : Type} [CommRing A] [Algebra R A]

/-- The actual point of the represented rank-two split torus with coordinates
`a` and `b`. -/
noncomputable def rankTwoTorusPoint (a b : Aˣ) :
    (splitTorus R 2).Points A :=
  AffineGroupHopf.Points.ofAlgHom
    (Algebra.TensorProduct.lift
      (StandardModularIntegralA1.multiplicativePointAlgHom R a)
      ((StandardModularIntegralA1.multiplicativePointAlgHom R b).comp
        (splitTorusOneEquiv R).toAlgEquiv.toAlgHom)
      (fun _ _ => Commute.all _ _))

/-- Evaluation of a character on an actual rank-two torus point. -/
theorem rankTwoTorusPoint_torusCharacter
    (a b : Aˣ) (x : CharacterLattice) :
    rankTwoTorusPoint R a b (torusCharacter R 2 x) =
      ((a ^ x 0 : Aˣ) : A) * ((b ^ x 1 : Aˣ) : A) := by
  change (StandardModularIntegralA1.multiplicativePointAlgHom R a)
      (LaurentPolynomial.T (x 0)) *
    (StandardModularIntegralA1.multiplicativePointAlgHom R b)
      (splitTorusOneEquiv R
        ((LaurentPolynomial.T (x 1) : LaurentPolynomial R) ⊗ₜ[R] (1 : R))) = _
  rw [splitTorusOneEquiv_tmul]
  simp [StandardModularIntegralA1.multiplicativePointAlgHom,
    LaurentPolynomial.eval₂_T]

/-- The reflected character evaluates on `(a,b)` as the original character
evaluates on the Weyl-conjugate torus point `(b,a)`. -/
theorem rankTwoTorusPoint_reflection_torusCharacter
    (a b : Aˣ) (x : CharacterLattice) :
    rankTwoTorusPoint R b a (torusCharacter R 2 x) =
      rankTwoTorusPoint R a b
        (torusCharacter R 2 (standardRootDatum.reflection 0 x)) := by
  rw [rankTwoTorusPoint_torusCharacter,
    rankTwoTorusPoint_torusCharacter,
    standardRootDatum_reflection_zero_apply]
  simp only [swapCoordinates, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  exact mul_comm _ _

end TorusPoints

section RepresentedPoints

variable (R : Type) [CommRing R] [IsDomain R]
variable {A : Type} [CommRing A] [Algebra R A]

/-- The image of an actual represented rank-two torus point in `GL₂`. -/
noncomputable def diagonalTorusImagePoint (a b : Aˣ) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A :=
  AffineGroupHopf.Hom.pointsMap
    (GL2SplitReductive.diagonalTorus (R := R))
    (rankTwoTorusPoint R a b)

noncomputable def diagonalTorusPointMatrix (a b : Aˣ) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk''
    !![(a : A), 0; 0, (b : A)] (by
      rw [Matrix.det_fin_two]
      simp)

theorem diagonalTorusImagePoint_matrix (a b : Aˣ) :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R
        (diagonalTorusImagePoint R a b) =
      diagonalTorusPointMatrix a b := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change rankTwoTorusPoint R a b
      (GL2SplitReductive.diagonalTorus (R := R)
        (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [GL2SplitReductive.diagonalTorus_entry]
  fin_cases i <;> fin_cases j
  · change rankTwoTorusPoint R a b
      (torusCharacter R 2 GL2SplitReductive.firstWeight) = (a : A)
    rw [rankTwoTorusPoint_torusCharacter]
    simp [GL2SplitReductive.firstWeight]
  · change rankTwoTorusPoint R a b 0 = 0
    exact (AffineGroupHopf.Points.toAlgHom
      (rankTwoTorusPoint R a b)).map_zero
  · change rankTwoTorusPoint R a b 0 = 0
    exact (AffineGroupHopf.Points.toAlgHom
      (rankTwoTorusPoint R a b)).map_zero
  · change rankTwoTorusPoint R a b
      (torusCharacter R 2 GL2SplitReductive.secondWeight) = (b : A)
    rw [rankTwoTorusPoint_torusCharacter]
    simp [GL2SplitReductive.secondWeight]

/-- The actual represented Weyl point obtained from the opposite root maps. -/
noncomputable def rootBuiltWeylPoint :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A :=
  StandardModularIntegralA1.upperImagePoint R (1 : A) *
    StandardModularIntegralA1.lowerImagePoint R (-1 : A) *
      StandardModularIntegralA1.upperImagePoint R (1 : A)

/-- The actual represented diagonal point attached to a cocharacter. -/
noncomputable def diagonalCocharacterPoint
    (x : CocharacterLattice) (t : Aˣ) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A :=
  diagonalTorusImagePoint R (t ^ x 0) (t ^ x 1)

theorem rootBuiltWeylPoint_matrix :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R
        (rootBuiltWeylPoint R (A := A)) =
      rootBuiltWeylPointMatrix (A := A) := by
  change GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R
      (rootBuiltWeylPoint R (A := A)) = _
  rw [rootBuiltWeylPoint,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [StandardModularIntegralA1.upperImagePoint_matrix,
    StandardModularIntegralA1.lowerImagePoint_matrix,
    rootBuiltWeylPointMatrix]

theorem diagonalCocharacterPoint_matrix
    (x : CocharacterLattice) (t : Aˣ) :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R
        (diagonalCocharacterPoint R x t) =
      diagonalCocharacterPointMatrix x t := by
  rw [diagonalCocharacterPoint, diagonalTorusImagePoint_matrix]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalCocharacterPointMatrix, diagonalTorusPointMatrix]

/-- Conjugation by the actual represented root-built Weyl point realizes the
positive-root coreflection on every cocharacter of the diagonal torus. -/
theorem rootBuiltWeylPoint_conjugates_diagonalCocharacter
    (x : CocharacterLattice) (t : Aˣ) :
    rootBuiltWeylPoint R (A := A) * diagonalCocharacterPoint R x t *
        (rootBuiltWeylPoint R (A := A))⁻¹ =
      diagonalCocharacterPoint R
        (standardRootDatum.coreflection 0 x) t := by
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R).injective
  rw [map_mul, map_mul, map_inv, rootBuiltWeylPoint_matrix,
    diagonalCocharacterPoint_matrix,
    diagonalCocharacterPoint_matrix]
  exact rootBuiltWeyl_conjugates_diagonalCocharacter x t

/-- On every commutative algebra-valued point, the actual root-built Weyl
point conjugates the represented positive root subgroup to the negative root
subgroup. -/
theorem rootBuiltWeylPoint_conjugates_upperRoot (x : A) :
    rootBuiltWeylPoint R (A := A) *
        StandardModularIntegralA1.upperImagePoint R x *
          (rootBuiltWeylPoint R (A := A))⁻¹ =
      StandardModularIntegralA1.lowerImagePoint R (-x) := by
  have hupper :
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R)
          (StandardModularIntegralA1.upperImagePoint R x) =
        StandardModularIntegralA1.upperPointMatrix x := by
    change (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R)
        (StandardModularIntegralA1.upperImagePoint R x) = _
    exact StandardModularIntegralA1.upperImagePoint_matrix R x
  have hlower :
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R)
          (StandardModularIntegralA1.lowerImagePoint R (-x)) =
        StandardModularIntegralA1.lowerPointMatrix (-x) := by
    change (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R)
        (StandardModularIntegralA1.lowerImagePoint R (-x)) = _
    exact StandardModularIntegralA1.lowerImagePoint_matrix R (-x)
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R).injective
  rw [map_mul, map_mul, map_inv, rootBuiltWeylPoint_matrix,
    hupper, hlower]
  exact rootBuiltWeyl_conjugates_upperPointMatrix x

/-- On every commutative algebra-valued point, the actual root-built Weyl
point conjugates the represented negative root subgroup to the positive root
subgroup. -/
theorem rootBuiltWeylPoint_conjugates_lowerRoot (x : A) :
    rootBuiltWeylPoint R (A := A) *
        StandardModularIntegralA1.lowerImagePoint R x *
          (rootBuiltWeylPoint R (A := A))⁻¹ =
      StandardModularIntegralA1.upperImagePoint R (-x) := by
  have hlower :
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R)
          (StandardModularIntegralA1.lowerImagePoint R x) =
        StandardModularIntegralA1.lowerPointMatrix x := by
    change (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R)
        (StandardModularIntegralA1.lowerImagePoint R x) = _
    exact StandardModularIntegralA1.lowerImagePoint_matrix R x
  have hupper :
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R)
          (StandardModularIntegralA1.upperImagePoint R (-x)) =
        StandardModularIntegralA1.upperPointMatrix (-x) := by
    change (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R)
        (StandardModularIntegralA1.upperImagePoint R (-x)) = _
    exact StandardModularIntegralA1.upperImagePoint_matrix R (-x)
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R).injective
  rw [map_mul, map_mul, map_inv, rootBuiltWeylPoint_matrix,
    hlower, hupper]
  exact rootBuiltWeyl_conjugates_lowerPointMatrix x

end RepresentedPoints

end StandardModularIntegralA1WeylAction
end VasiuICM
