import RequestProject.Vasiu.GL2SplitReductive
import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Concrete.SplitTorusBaseChange

set_option backward.isDefEq.respectTransparency false

namespace VasiuICM
namespace StandardModularIntegralA1

/-!
# An integral rank-one datum in the represented standard `GL₂`

This is an object-level prerequisite for the missing integral reductivity
bridge.  It records the actual coroot and the rank-one identities over every
commutative algebra.  It is not a reductivity predicate.
-/

open scoped TensorProduct

universe u

variable (R : Type u) [CommRing R] [IsDomain R]

abbrev C := GeneralLinearCoordinate.Coordinate (Fin 2) R

noncomputable local instance : HopfAlgebra R (C R) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) R

noncomputable def corootMatrix :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial R) :=
  !![LaurentPolynomial.T 1, 0;
     0, LaurentPolynomial.T (-1)]

theorem corootMatrix_det : Matrix.det (corootMatrix R) = 1 := by
  rw [Matrix.det_fin_two]
  change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) - 0 * 0 = 1
  rw [zero_mul, sub_zero, ← LaurentPolynomial.T_add]
  norm_num

noncomputable def corootMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial R) :=
  Matrix.GeneralLinearGroup.mk'' (corootMatrix R) (by
    rw [corootMatrix_det]
    exact isUnit_one)

noncomputable def corootPullback : C R →ₐ[R] LaurentPolynomial R :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) R (corootMatrixUnit R)

@[simp] theorem corootPullback_entry (i j : Fin 2) :
    corootPullback R (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then if i = 0 then LaurentPolynomial.T 1
      else LaurentPolynomial.T (-1) else 0 := by
  rw [corootPullback, GeneralLinearCoordinate.pointOfMatrix_entry]
  change corootMatrix R i j = _
  fin_cases i <;> fin_cases j <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, corootMatrix]

theorem corootPullback_counit :
    (Bialgebra.counitAlgHom R (LaurentPolynomial R)).comp
        (corootPullback R) =
      GeneralLinearCoordinate.counitAlgHom (Fin 2) R := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, GeneralLinearCoordinate.counitAlgHom_entry]

theorem corootPullback_comul :
    (Algebra.TensorProduct.map (corootPullback R) (corootPullback R)).comp
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) R) =
      (Bialgebra.comulAlgHom R (LaurentPolynomial R)).comp
        (corootPullback R) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, GeneralLinearCoordinate.comulAlgHom_entry, Fin.sum_univ_two]

noncomputable def coroot :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup R)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R) :=
  BialgHom.ofAlgHom (corootPullback R) (corootPullback_counit R)
    (corootPullback_comul R)

@[simp] theorem coroot_entry (i j : Fin 2) :
    coroot R (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then if i = 0 then LaurentPolynomial.T 1
      else LaurentPolynomial.T (-1) else 0 :=
  corootPullback_entry R i j

section ScalarExtension

variable {R : Type u} [CommRing R] [IsDomain R]
variable (S : Type u) [CommRing S] [IsDomain S] [Algebra R S]

noncomputable local instance : HopfAlgebra R
    (GeneralLinearCoordinate.Coordinate (Fin 2) R) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) R

noncomputable local instance : HopfAlgebra S
    (GeneralLinearCoordinate.Coordinate (Fin 2) S) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) S
omit [IsDomain R] [IsDomain S] in
/-- Mathlib Dec 2026 helper: the base-change identification sends `1 ⊗ 0` to `0`. -/
theorem laurentBaseChange_one_tmul_zero :
    laurentBaseChangeBialgEquiv R S ((1 : S) ⊗ₜ[R] (0 : LaurentPolynomial R)) = 0 := by
  rw [TensorProduct.tmul_zero, map_zero]

/-- The integral coroot is unchanged by the canonical represented scalar
extension identifications for the multiplicative group and `GL₂`. -/
theorem coroot_baseChange_to_standard :
    AffineGroupHopf.Hom.comp
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) R S).symm.toBialgHom
        (AffineGroupHopf.Hom.comp
          (AffineGroupHopf.Hom.baseChange S (coroot R))
          (multiplicativeGroupBaseChangeEquiv R S).toBialgHom) =
      coroot S := by
  apply BialgHom.coe_toAlgHom_injective
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  simp only [AffineGroupHopf.Hom.comp, BialgHom.comp_toAlgHom,
    AlgHom.comp_apply]
  change (multiplicativeGroupBaseChangeEquiv R S)
      (AffineGroupHopf.Hom.baseChange S (coroot R)
        ((GeneralLinearCoordinate.coordinateBaseChangeEquiv (Fin 2) R S).symm
          (GeneralLinearCoordinate.entry (Fin 2) S i j))) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeEquiv_symm_entry]
  change (multiplicativeGroupBaseChangeEquiv R S)
      (AffineGroupHopf.Hom.baseChange S (coroot R)
        ((1 : S) ⊗ₜ[R]
          (GeneralLinearCoordinate.entry (Fin 2) R i j))) = _
  rw [AffineGroupHopf.Hom.baseChange_tmul, coroot_entry]
  change _ = coroot S (GeneralLinearCoordinate.entry (Fin 2) S i j)
  rw [coroot_entry]
  -- Mathlib Dec 2026: the closing simp needs Mathlib's default transparency.
  set_option backward.isDefEq.respectTransparency true in
  fin_cases i <;> fin_cases j <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, multiplicativeGroupBaseChangeEquiv,
      laurentBaseChangeBialgEquiv_one_tmul_T]
  · exact laurentBaseChangeBialgEquiv_one_tmul_T R S 1
  · exact laurentBaseChange_one_tmul_zero (R := R) (S := S)
  · exact laurentBaseChange_one_tmul_zero (R := R) (S := S)
  · exact laurentBaseChangeBialgEquiv_one_tmul_T R S (-1)

end ScalarExtension

section PointRelations

variable {A : Type} [CommRing A] [Algebra R A]

noncomputable def additivePoint (x : A) :
    (AdditiveGroupCoordinate.affineGroup R).Points A :=
  AffineGroupHopf.Points.ofAlgHom (Polynomial.aeval x)

noncomputable def multiplicativePointAlgHom (t : Aˣ) :
    LaurentPolynomial R →ₐ[R] A where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap R A) t
  commutes' r := LaurentPolynomial.eval₂_C (algebraMap R A) t r

noncomputable def multiplicativePoint (t : Aˣ) :
    (AffineGroupHopf.multiplicativeGroup R).Points A :=
  AffineGroupHopf.Points.ofAlgHom (multiplicativePointAlgHom R t)

noncomputable def upperPointMatrix (x : A) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk'' !![1, x; 0, 1] (by
    rw [Matrix.det_fin_two]
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord])

noncomputable def lowerPointMatrix (x : A) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk'' !![1, 0; x, 1] (by
    rw [Matrix.det_fin_two]
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord])

noncomputable def corootPointMatrix (t : Aˣ) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk''
    !![(t : A), 0; 0, ((t⁻¹ : Aˣ) : A)] (by
      rw [Matrix.det_fin_two]
      simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord])

theorem upperRoot_point_matrix (x : A) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (GL2SplitReductive.upperRoot (R := R)) (additivePoint R x)) =
      upperPointMatrix x := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change additivePoint R x
      (GL2SplitReductive.upperRoot (R := R)
        (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [GL2SplitReductive.upperRoot_entry]
  fin_cases i <;> fin_cases j <;>
    change (Polynomial.aeval x) _ = _ <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperPointMatrix]

theorem lowerRoot_point_matrix (x : A) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (GL2SplitReductive.lowerRoot (R := R)) (additivePoint R x)) =
      lowerPointMatrix x := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change additivePoint R x
      (GL2SplitReductive.lowerRoot (R := R)
        (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [GL2SplitReductive.lowerRoot_entry]
  fin_cases i <;> fin_cases j <;>
    change (Polynomial.aeval x) _ = _ <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, lowerPointMatrix]

theorem coroot_point_matrix (t : Aˣ) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R
      (AffineGroupHopf.Hom.pointsMap (A := A) (coroot R)
        (multiplicativePoint R t)) = corootPointMatrix t := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change multiplicativePoint R t
      (coroot R (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [coroot_entry]
  fin_cases i <;> fin_cases j <;>
    change multiplicativePointAlgHom R t _ = _ <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, multiplicativePointAlgHom, corootPointMatrix,
      LaurentPolynomial.eval₂_T]

theorem coroot_conjugates_upper_matrix (t : Aˣ) (x : A) :
    corootPointMatrix t * upperPointMatrix x * corootPointMatrix (t⁻¹) =
      upperPointMatrix ((t : A) ^ 2 * x) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upperPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem coroot_conjugates_lower_matrix (t : Aˣ) (x : A) :
    corootPointMatrix t * lowerPointMatrix x * corootPointMatrix (t⁻¹) =
      lowerPointMatrix (((t⁻¹ : Aˣ) : A) ^ 2 * x) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem opposite_root_gauss_matrix_of_unit
    (u v : A) (s : Aˣ) (hs : (s : A) = 1 + u * v) :
    upperPointMatrix u * lowerPointMatrix v =
      lowerPointMatrix (v * ((s⁻¹ : Aˣ) : A)) *
        corootPointMatrix s *
        upperPointMatrix (u * ((s⁻¹ : Aˣ) : A)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperPointMatrix, lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    exact hs.symm
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperPointMatrix, lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    calc
      u = ((s : A) * ((s⁻¹ : Aˣ) : A)) * u := by
        rw [Units.mul_inv, one_mul]
      _ = (s : A) * (u * ((s⁻¹ : Aˣ) : A)) := by ring
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperPointMatrix, lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperPointMatrix, lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    calc
      1 = (1 + u * v) * ((s⁻¹ : Aˣ) : A) := by
        rw [← hs, Units.mul_inv]
      _ = v * (u * ((s⁻¹ : Aˣ) : A)) + ((s⁻¹ : Aˣ) : A) := by ring

theorem opposite_root_gauss_matrix
    (u v : A) (huv : IsUnit (1 + u * v)) :
    upperPointMatrix u * lowerPointMatrix v =
      lowerPointMatrix (v * ((huv.unit⁻¹ : Aˣ) : A)) *
        corootPointMatrix huv.unit *
        upperPointMatrix (u * ((huv.unit⁻¹ : Aˣ) : A)) := by
  exact opposite_root_gauss_matrix_of_unit u v huv.unit huv.unit_spec

theorem weyl_coroot_relation (t : Aˣ) :
    upperPointMatrix (t : A) *
        lowerPointMatrix (-((t⁻¹ : Aˣ) : A)) *
        upperPointMatrix (t : A) =
      corootPointMatrix t *
        (upperPointMatrix (1 : A) * lowerPointMatrix (-1 : A) *
          upperPointMatrix (1 : A)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperPointMatrix, lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def upperImagePoint (x : A) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A)
    (GL2SplitReductive.upperRoot (R := R)) (additivePoint R x)

noncomputable def lowerImagePoint (x : A) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A)
    (GL2SplitReductive.lowerRoot (R := R)) (additivePoint R x)

noncomputable def corootImagePoint (t : Aˣ) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) (coroot R)
    (multiplicativePoint R t)

noncomputable def rootPoint
    (root : AffineGroupHopf.Hom
      (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R))
    (x : A) : (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) root (additivePoint R x)

noncomputable def torusPoint
    (torus : AffineGroupHopf.Hom
      (AffineGroupHopf.multiplicativeGroup R)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R))
    (t : Aˣ) : (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) torus (multiplicativePoint R t)

theorem upperImagePoint_matrix (x : A) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R
      (upperImagePoint R x) = upperPointMatrix x :=
  upperRoot_point_matrix R x

theorem lowerImagePoint_matrix (x : A) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R
      (lowerImagePoint R x) = lowerPointMatrix x :=
  lowerRoot_point_matrix R x

theorem corootImagePoint_matrix (t : Aˣ) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R
      (corootImagePoint R t) = corootPointMatrix t :=
  coroot_point_matrix R t

theorem coroot_conjugates_upper_points (t : Aˣ) (x : A) :
    corootImagePoint R t * upperImagePoint R x * corootImagePoint R (t⁻¹) =
      upperImagePoint R ((t : A) ^ 2 * x) := by
  apply (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R).injective
  rw [GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [upperImagePoint_matrix, corootImagePoint_matrix]
  exact coroot_conjugates_upper_matrix t x

theorem coroot_conjugates_lower_points (t : Aˣ) (x : A) :
    corootImagePoint R t * lowerImagePoint R x * corootImagePoint R (t⁻¹) =
      lowerImagePoint R (((t⁻¹ : Aˣ) : A) ^ 2 * x) := by
  apply (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R).injective
  rw [GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [lowerImagePoint_matrix, corootImagePoint_matrix]
  exact coroot_conjugates_lower_matrix t x

theorem opposite_root_gauss_points
    (u v : A) (huv : IsUnit (1 + u * v)) :
    upperImagePoint R u * lowerImagePoint R v =
      lowerImagePoint R (v * ((huv.unit⁻¹ : Aˣ) : A)) *
        corootImagePoint R huv.unit *
        upperImagePoint R (u * ((huv.unit⁻¹ : Aˣ) : A)) := by
  apply (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R).injective
  rw [GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [upperImagePoint_matrix, lowerImagePoint_matrix,
    corootImagePoint_matrix]
  exact opposite_root_gauss_matrix u v huv

theorem weyl_coroot_relation_points (t : Aˣ) :
    upperImagePoint R (t : A) *
        lowerImagePoint R (-((t⁻¹ : Aˣ) : A)) *
        upperImagePoint R (t : A) =
      corootImagePoint R t *
        (upperImagePoint R (1 : A) * lowerImagePoint R (-1 : A) *
          upperImagePoint R (1 : A)) := by
  apply (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) R).injective
  rw [GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [upperImagePoint_matrix, lowerImagePoint_matrix,
    corootImagePoint_matrix]
  exact weyl_coroot_relation t

end PointRelations

structure Datum where
  coroot : AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup R)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R)
  upperRoot : AffineGroupHopf.Hom
      (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R)
  lowerRoot : AffineGroupHopf.Hom
      (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R)
  coroot_conjugates_upper :
    ∀ {A : Type} [CommRing A] [Algebra R A] (t : Aˣ) (x : A),
      torusPoint R coroot t * rootPoint R upperRoot x *
          torusPoint R coroot (t⁻¹) =
        rootPoint R upperRoot ((t : A) ^ 2 * x)
  coroot_conjugates_lower :
    ∀ {A : Type} [CommRing A] [Algebra R A] (t : Aˣ) (x : A),
      torusPoint R coroot t * rootPoint R lowerRoot x *
          torusPoint R coroot (t⁻¹) =
        rootPoint R lowerRoot (((t⁻¹ : Aˣ) : A) ^ 2 * x)
  opposite_root_gauss :
    ∀ {A : Type} [CommRing A] [Algebra R A] (u v : A)
      (huv : IsUnit (1 + u * v)),
      rootPoint R upperRoot u * rootPoint R lowerRoot v =
        rootPoint R lowerRoot (v * ((huv.unit⁻¹ : Aˣ) : A)) *
          torusPoint R coroot huv.unit *
          rootPoint R upperRoot (u * ((huv.unit⁻¹ : Aˣ) : A))
  weyl_coroot_relation :
    ∀ {A : Type} [CommRing A] [Algebra R A] (t : Aˣ),
      rootPoint R upperRoot (t : A) *
          rootPoint R lowerRoot (-((t⁻¹ : Aˣ) : A)) *
          rootPoint R upperRoot (t : A) =
        torusPoint R coroot t *
          (rootPoint R upperRoot (1 : A) * rootPoint R lowerRoot (-1 : A) *
            rootPoint R upperRoot (1 : A))

noncomputable def standardDatum : Datum R where
  coroot := coroot R
  upperRoot := GL2SplitReductive.upperRoot (R := R)
  lowerRoot := GL2SplitReductive.lowerRoot (R := R)
  coroot_conjugates_upper := by
    intro A _ _ t x
    exact coroot_conjugates_upper_points R t x
  coroot_conjugates_lower := by
    intro A _ _ t x
    exact coroot_conjugates_lower_points R t x
  opposite_root_gauss := by
    intro A _ _ u v huv
    exact opposite_root_gauss_points R u v huv
  weyl_coroot_relation := by
    intro A _ _ t
    exact weyl_coroot_relation_points R t

end StandardModularIntegralA1
end VasiuICM
