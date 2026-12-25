import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import RequestProject.Vasiu.GL2SplitReductive

set_option backward.isDefEq.respectTransparency false

namespace VasiuICM
namespace StandardGL2RankOne

/-!
# The represented determinant-one subgroup in standard `GL₂`

This module constructs the actual determinant character of standard
represented `GL₂/K` over an arbitrary field and defines `SL₂/K` as its
scheme-theoretic kernel.  Unlike the older rational-only modular definition,
this construction applies at every field-valued fibre of the represented
modular Zariski closure.

This is the first rank-one ingredient for the genuine SGA 3 reductivity
argument.  It does not use or conclude the legacy weighted-root-generation
predicate.
-/

open scoped TensorProduct

universe u

variable (K : Type u) [Field K]

abbrev C := GeneralLinearCoordinate.Coordinate (Fin 2) K

noncomputable local instance : HopfAlgebra K (C K) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) K

noncomputable def determinantElement : C K :=
  algebraMap (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) K) (C K)
    (GeneralLinearCoordinate.universalDeterminant (Fin 2) K)

theorem determinantElement_isUnit : IsUnit (determinantElement K) :=
  IsLocalization.Away.algebraMap_isUnit
    (GeneralLinearCoordinate.universalDeterminant (Fin 2) K)

noncomputable def determinantUnit : (C K)ˣ :=
  (determinantElement_isUnit K).unit

@[simp] theorem determinantUnit_val :
    (determinantUnit K : C K) = determinantElement K :=
  (determinantElement_isUnit K).unit_spec

@[simp] theorem universalMatrixUnit_det :
    Matrix.det
      (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) K :
        Matrix (Fin 2) (Fin 2) (C K)) = determinantElement K := by
  change Matrix.det
      (GeneralLinearCoordinate.matrixOfPoint (Fin 2) K (AlgHom.id K (C K))) = _
  rw [GeneralLinearCoordinate.det_matrixOfPoint]
  rfl

noncomputable def determinantAlgHom : LaurentPolynomial K →ₐ[K] C K :=
  AddMonoidAlgebra.lift K (C K) ℤ
    ((Units.coeHom (C K)).comp (zpowersHom (C K)ˣ (determinantUnit K)))

@[simp] theorem determinantAlgHom_T (n : ℤ) :
    determinantAlgHom K (LaurentPolynomial.T n) =
      ((determinantUnit K ^ n : (C K)ˣ) : C K) := by
  rw [LaurentPolynomial.T, determinantAlgHom, AddMonoidAlgebra.lift_single]
  simp only [one_smul, MonoidHom.comp_apply, Units.coeHom_apply,
    zpowersHom_apply]
  rfl

@[simp] theorem counit_determinantElement :
    GeneralLinearCoordinate.counitAlgHom (Fin 2) K (determinantElement K) = 1 := by
  rw [determinantElement, GeneralLinearCoordinate.counitAlgHom,
    GeneralLinearCoordinate.pointOfMatrix_algebraMap,
    GeneralLinearCoordinate.polynomialEval_universalDeterminant]
  simp

@[simp] theorem comul_determinantElement :
    GeneralLinearCoordinate.comulAlgHom (Fin 2) K (determinantElement K) =
      determinantElement K ⊗ₜ[K] determinantElement K := by
  rw [determinantElement, GeneralLinearCoordinate.comulAlgHom,
    GeneralLinearCoordinate.pointOfMatrix_algebraMap,
    GeneralLinearCoordinate.polynomialEval_universalDeterminant]
  simp [GeneralLinearCoordinate.productUniversalMatrix,
    GeneralLinearCoordinate.leftUniversalMatrix,
    GeneralLinearCoordinate.rightUniversalMatrix,
    GeneralLinearCoordinate.mapMatrixToLeftTensor,
    GeneralLinearCoordinate.mapMatrixToRightTensor]
  have hleft : Matrix.det
      ((GeneralLinearCoordinate.universalMatrixUnit (Fin 2) K :
        Matrix (Fin 2) (Fin 2) (C K)).map
          (Algebra.TensorProduct.includeLeft : (C K) →ₐ[K] (C K) ⊗[K] (C K))) =
      (Algebra.TensorProduct.includeLeft : (C K) →ₐ[K] (C K) ⊗[K] (C K))
        (Matrix.det (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) K :
          Matrix (Fin 2) (Fin 2) (C K))) := by
    symm
    simpa [RingHom.mapMatrix_apply] using!
      RingHom.map_det
        (Algebra.TensorProduct.includeLeft : (C K) →ₐ[K] (C K) ⊗[K] (C K)).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) K :
          Matrix (Fin 2) (Fin 2) (C K))
  have hright : Matrix.det
      ((GeneralLinearCoordinate.universalMatrixUnit (Fin 2) K :
        Matrix (Fin 2) (Fin 2) (C K)).map
          (Algebra.TensorProduct.includeRight : (C K) →ₐ[K] (C K) ⊗[K] (C K))) =
      (Algebra.TensorProduct.includeRight : (C K) →ₐ[K] (C K) ⊗[K] (C K))
        (Matrix.det (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) K :
          Matrix (Fin 2) (Fin 2) (C K))) := by
    symm
    simpa [RingHom.mapMatrix_apply] using!
      RingHom.map_det
        (Algebra.TensorProduct.includeRight : (C K) →ₐ[K] (C K) ⊗[K] (C K)).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) K :
          Matrix (Fin 2) (Fin 2) (C K))
  rw [hleft, hright, universalMatrixUnit_det]
  change (determinantElement K ⊗ₜ[K] (1 : C K)) *
      ((1 : C K) ⊗ₜ[K] determinantElement K) =
    determinantElement K ⊗ₜ[K] determinantElement K
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem determinantAlgHom_counit :
    (Bialgebra.counitAlgHom K (C K)).comp (determinantAlgHom K) =
      Bialgebra.counitAlgHom K (LaurentPolynomial K) := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  rw [show AddMonoidAlgebra.single n (1 : K) = LaurentPolynomial.T n by rfl]
  rw [AlgHom.comp_apply, determinantAlgHom_T]
  have hunit : Units.map
      (Bialgebra.counitAlgHom K (C K)).toMonoidHom (determinantUnit K) = 1 := by
    apply Units.ext
    change (Bialgebra.counitAlgHom K (C K)) (determinantUnit K : C K) = (1 : K)
    rw [determinantUnit_val]
    exact counit_determinantElement K
  have hleft : (Bialgebra.counitAlgHom K (C K))
      ((determinantUnit K ^ n : (C K)ˣ) : C K) = 1 := by
    calc
      (Bialgebra.counitAlgHom K (C K))
          ((determinantUnit K ^ n : (C K)ˣ) : C K) =
          ((Units.map (Bialgebra.counitAlgHom K (C K)).toMonoidHom
            (determinantUnit K ^ n) : Kˣ) : K) := rfl
      _ = ((Units.map (Bialgebra.counitAlgHom K (C K)).toMonoidHom
            (determinantUnit K)) ^ n : Kˣ) := by rw [map_zpow]
      _ = 1 := by rw [hunit, one_zpow]; rfl
  rw [hleft]
  symm
  change Coalgebra.counit (R := K)
      (AddMonoidAlgebra.single n (1 : K)) = 1
  rw [AddMonoidAlgebra.counit_single (R := K) (A := K)]
  simp

@[simp] theorem laurent_comul_T (n : ℤ) :
    Bialgebra.comulAlgHom K (LaurentPolynomial K) (LaurentPolynomial.T n) =
      LaurentPolynomial.T n ⊗ₜ[K] LaurentPolynomial.T n := by
  change Coalgebra.comul (R := K) (AddMonoidAlgebra.single n (1 : K)) = _
  rw [AddMonoidAlgebra.comul_single]
  rw [show Coalgebra.comul (R := K) (1 : K) =
      ((1 : K) ⊗ₜ[K] (1 : K)) by
    exact map_one (Bialgebra.comulAlgHom K K)]
  rw [TensorProduct.map_tmul]
  rfl

theorem comul_determinantUnit_zpow (n : ℤ) :
    (Bialgebra.comulAlgHom K (C K))
        ((determinantUnit K ^ n : (C K)ˣ) : C K) =
      ((determinantUnit K ^ n : (C K)ˣ) : C K) ⊗ₜ[K]
        ((determinantUnit K ^ n : (C K)ˣ) : C K) := by
  let delta := Bialgebra.comulAlgHom K (C K)
  let left : (C K) →ₐ[K] (C K) ⊗[K] (C K) := Algebra.TensorProduct.includeLeft
  let right : (C K) →ₐ[K] (C K) ⊗[K] (C K) := Algebra.TensorProduct.includeRight
  have hunit : Units.map delta.toMonoidHom (determinantUnit K) =
      Units.map left.toMonoidHom (determinantUnit K) *
        Units.map right.toMonoidHom (determinantUnit K) := by
    apply Units.ext
    change delta (determinantUnit K : C K) =
      left (determinantUnit K : C K) * right (determinantUnit K : C K)
    rw [determinantUnit_val]
    change GeneralLinearCoordinate.comulAlgHom (Fin 2) K (determinantElement K) = _
    rw [comul_determinantElement]
    change determinantElement K ⊗ₜ[K] determinantElement K =
      (determinantElement K ⊗ₜ[K] (1 : C K)) *
        ((1 : C K) ⊗ₜ[K] determinantElement K)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  calc
    delta ((determinantUnit K ^ n : (C K)ˣ) : C K) =
        ((Units.map delta.toMonoidHom (determinantUnit K ^ n) :
          ((C K) ⊗[K] (C K))ˣ) : (C K) ⊗[K] (C K)) := rfl
    _ = ((Units.map delta.toMonoidHom (determinantUnit K)) ^ n :
          ((C K) ⊗[K] (C K))ˣ) := by rw [map_zpow]
    _ = ((Units.map left.toMonoidHom (determinantUnit K) *
          Units.map right.toMonoidHom (determinantUnit K)) ^ n :
          ((C K) ⊗[K] (C K))ˣ) := by rw [hunit]
    _ = ((Units.map left.toMonoidHom (determinantUnit K ^ n) *
          Units.map right.toMonoidHom (determinantUnit K ^ n) :
          ((C K) ⊗[K] (C K))ˣ) : (C K) ⊗[K] (C K)) := by
      apply congrArg Units.val
      calc
        (Units.map left.toMonoidHom (determinantUnit K) *
            Units.map right.toMonoidHom (determinantUnit K)) ^ n =
            (Units.map left.toMonoidHom (determinantUnit K)) ^ n *
              (Units.map right.toMonoidHom (determinantUnit K)) ^ n := by
          have hcomm : Commute
              (Units.map left.toMonoidHom (determinantUnit K))
              (Units.map right.toMonoidHom (determinantUnit K)) := by
            apply Units.ext
            change left (determinantUnit K : C K) *
                right (determinantUnit K : C K) =
              right (determinantUnit K : C K) *
                left (determinantUnit K : C K)
            exact mul_comm _ _
          exact hcomm.mul_zpow n
        _ = Units.map left.toMonoidHom (determinantUnit K ^ n) *
              Units.map right.toMonoidHom (determinantUnit K ^ n) := by
          rw [map_zpow, map_zpow]
    _ = ((determinantUnit K ^ n : (C K)ˣ) : C K) ⊗ₜ[K]
          ((determinantUnit K ^ n : (C K)ˣ) : C K) := by
      change (((determinantUnit K ^ n : (C K)ˣ) : C K) ⊗ₜ[K] (1 : C K)) *
          ((1 : C K) ⊗ₜ[K] ((determinantUnit K ^ n : (C K)ˣ) : C K)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem determinantAlgHom_comul :
    (Algebra.TensorProduct.map (determinantAlgHom K) (determinantAlgHom K)).comp
        (Bialgebra.comulAlgHom K (LaurentPolynomial K)) =
      (Bialgebra.comulAlgHom K (C K)).comp (determinantAlgHom K) := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  rw [show AddMonoidAlgebra.single n (1 : K) = LaurentPolynomial.T n by rfl]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, laurent_comul_T,
    Algebra.TensorProduct.map_tmul, determinantAlgHom_T,
    comul_determinantUnit_zpow]

noncomputable def determinant :
    AffineGroupHopf.Hom (GeneralLinearCoordinate.affineGroup (Fin 2) K)
      (AffineGroupHopf.multiplicativeGroup K) :=
  BialgHom.ofAlgHom (determinantAlgHom K) (determinantAlgHom_counit K)
    (determinantAlgHom_comul K)

/-- The actual represented determinant-one subgroup `SL₂/K`. -/
noncomputable def specialLinear :
    (GeneralLinearCoordinate.affineGroup (Fin 2) K).ClosedSubgroup :=
  AffineGroupHopf.Hom.kernel (determinant K)

/- The determinant element of the actual represented `GL₂` coordinate algebra,
written in its four matrix-entry generators.  Keeping this equality explicit
is useful when the determinant-kernel coordinate algebra is presented as the
four-variable hypersurface in the principal-density argument. -/
-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
theorem determinantElement_eq_entry_formula :
    determinantElement K =
      GeneralLinearCoordinate.entry (Fin 2) K 0 0 *
          GeneralLinearCoordinate.entry (Fin 2) K 1 1 -
        GeneralLinearCoordinate.entry (Fin 2) K 0 1 *
          GeneralLinearCoordinate.entry (Fin 2) K 1 0 := by
  unfold determinantElement GeneralLinearCoordinate.universalDeterminant
    GeneralLinearCoordinate.universalMatrix
  rw [Matrix.det_fin_two]
  simp [GeneralLinearCoordinate.entry, Matrix.mvPolynomialX]

/- The determinant-one equation is an actual relation in the represented
coordinate algebra, not merely a pointwise property.  This is the first
relation needed for the four-variable hypersurface presentation of the
determinant kernel used by the principal-density argument. -/
theorem determinantElement_sub_one_mem_specialLinearIdeal :
    determinantElement K - 1 ∈ (specialLinear K).ideal.toIdeal := by
  rw [specialLinear, AffineGroupHopf.Hom.kernel_ideal,
    AffineGroupHopf.Hom.kernelIdeal_toIdeal]
  have hx : LaurentPolynomial.T 1 - 1 ∈ HopfIdeal.augmentationIdeal K
      (LaurentPolynomial K) := by
    rw [HopfIdeal.mem_augmentationIdeal]
    simp
  have hm := Ideal.mem_map_of_mem (RingHomClass.toRingHom (determinant K)) hx
  have h1 : (RingHomClass.toRingHom (determinant K)) (LaurentPolynomial.T 1) =
      determinantElement K := by
    change determinantAlgHom K (LaurentPolynomial.T 1) = _
    rw [determinantAlgHom_T, zpow_one, determinantUnit_val]
  rw [map_sub, h1, map_one] at hm
  exact hm

/- The same genuine kernel relation in the four matrix-entry coordinates. -/
theorem determinant_entry_formula_sub_one_mem_specialLinearIdeal :
    (GeneralLinearCoordinate.entry (Fin 2) K 0 0 *
          GeneralLinearCoordinate.entry (Fin 2) K 1 1 -
        GeneralLinearCoordinate.entry (Fin 2) K 0 1 *
          GeneralLinearCoordinate.entry (Fin 2) K 1 0) - 1 ∈
      (specialLinear K).ideal.toIdeal := by
  rw [← determinantElement_eq_entry_formula K]
  exact determinantElement_sub_one_mem_specialLinearIdeal K

/- The same relation after passing to the actual represented `SL₂`
coordinate algebra.  This is the quotient relation used by the later
four-variable hypersurface presentation; it is not an additional pointwise
or caller-supplied determinant-one assumption. -/
theorem determinant_entry_formula_sub_one_specialLinearCoord :
    (specialLinear K).ideal.mkAlgHom
        (((GeneralLinearCoordinate.entry (Fin 2) K 0 0 *
          GeneralLinearCoordinate.entry (Fin 2) K 1 1 -
        GeneralLinearCoordinate.entry (Fin 2) K 0 1 *
          GeneralLinearCoordinate.entry (Fin 2) K 1 0) -
          (1 : GeneralLinearCoordinate.Coordinate (Fin 2) K))) = 0 := by
  exact (specialLinear K).ideal.mkAlgHom_eq_zero
    (determinant_entry_formula_sub_one_mem_specialLinearIdeal K)

/- The represented determinant kernel has exactly the determinant-one ideal.
   The reverse inclusion is proved by testing the quotient against the
   determinant character: once the determinant is one in a quotient, the
   character agrees with the counit on every Laurent monomial, so the kernel
   ideal is contained in the principal determinant-one ideal. -/
noncomputable def determinantSpanIdeal : Ideal (C K) :=
  Ideal.span {determinantElement K - 1}

theorem determinantSpanIdeal_le_specialLinearIdeal :
    determinantSpanIdeal K ≤ (specialLinear K).ideal.toIdeal := by
  rw [determinantSpanIdeal, Ideal.span_le]
  rintro x rfl
  exact determinantElement_sub_one_mem_specialLinearIdeal K

theorem determinantQuotient_algHom_T
    (I : Ideal (C K))
    (hdet : determinantElement K - 1 ∈ I) (n : ℤ) :
    (Ideal.Quotient.mkₐ K I).comp (determinantAlgHom K)
        (LaurentPolynomial.T n) =
      algebraMap K (C K ⧸ I)
        (Coalgebra.counit (R := K) (A := LaurentPolynomial K)
          (LaurentPolynomial.T n : LaurentPolynomial K)) := by
  let q : C K →ₐ[K] C K ⧸ I := Ideal.Quotient.mkₐ K I
  have hu : Units.map q.toMonoidHom (determinantUnit K) = 1 := by
    apply Units.ext
    change q (determinantUnit K : C K) = 1
    rw [determinantUnit_val]
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
    simpa [sub_eq_add_neg, add_comm] using! hdet
  change q (determinantAlgHom K (LaurentPolynomial.T n)) = _
  rw [determinantAlgHom_T]
  change q (((determinantUnit K ^ n : (C K)ˣ) : C K)) = _
  calc
    q (((determinantUnit K ^ n : (C K)ˣ) : C K)) =
        ((Units.map q.toMonoidHom (determinantUnit K ^ n) :
          (C K ⧸ I)ˣ) : C K ⧸ I) := rfl
    _ = ((Units.map q.toMonoidHom (determinantUnit K) ^ n :
          (C K ⧸ I)ˣ) : C K ⧸ I) := by rw [map_zpow]
    _ = 1 := by rw [hu, one_zpow]; rfl
    _ = algebraMap K (C K ⧸ I)
        (Coalgebra.counit (R := K) (A := LaurentPolynomial K)
          (LaurentPolynomial.T n : LaurentPolynomial K)) := by
      rw [LaurentPolynomial.counit_T]
      simp

theorem determinantQuotient_algHom_eq_counit
    (I : Ideal (C K)) (hdet : determinantElement K - 1 ∈ I) :
    (Ideal.Quotient.mkₐ K I).comp (determinantAlgHom K) =
      (Algebra.ofId K (C K ⧸ I)).comp
        (Bialgebra.counitAlgHom K (LaurentPolynomial K)) := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  rw [show AddMonoidAlgebra.single n (1 : K) = LaurentPolynomial.T n by rfl]
  exact determinantQuotient_algHom_T K I hdet n

theorem specialLinearIdeal_le_determinantSpanIdeal :
    (specialLinear K).ideal.toIdeal ≤ determinantSpanIdeal K := by
  rw [specialLinear, AffineGroupHopf.Hom.kernel_ideal,
    AffineGroupHopf.Hom.kernelIdeal_toIdeal]
  refine Ideal.map_le_iff_le_comap.mpr ?_
  intro x hx
  let I : Ideal (C K) := determinantSpanIdeal K
  have hcomp := determinantQuotient_algHom_eq_counit K I
    (Ideal.mem_span_singleton_self (determinantElement K - 1))
  have hx0 : Coalgebra.counit (R := K) x = 0 :=
    HopfIdeal.mem_augmentationIdeal.mp hx
  have hz := AlgHom.congr_fun hcomp x
  change (Ideal.Quotient.mkₐ K I) (determinantAlgHom K x) =
    algebraMap K (C K ⧸ I) (Coalgebra.counit (R := K) x) at hz
  rw [hx0, map_zero] at hz
  change determinantAlgHom K x ∈ I
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz

theorem specialLinearIdeal_eq_determinantSpanIdeal :
    (specialLinear K).ideal.toIdeal = determinantSpanIdeal K := by
  exact le_antisymm (specialLinearIdeal_le_determinantSpanIdeal K)
    (determinantSpanIdeal_le_specialLinearIdeal K)

/- The four-entry polynomial presentation of the actual represented
   determinant-one subgroup.  The order puts the bottom-right entry first,
   so the determinant relation becomes a primitive linear polynomial in one
   variable over a multivariate polynomial domain. -/
abbrev P := GeneralLinearCoordinate.MatrixPolynomial (Fin 2) K
noncomputable abbrev D := GeneralLinearCoordinate.universalDeterminant (Fin 2) K
abbrev S := (GeneralLinearCoordinate.affineGroup (Fin 2) K).Coord ⧸
  (specialLinear K).ideal.toIdeal

noncomputable def hypersurfaceIdeal : Ideal (P K) :=
  Ideal.span {D K - 1}

theorem detP_eq_entry_formula : D K - 1 =
    MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) - 1 := by
  unfold D GeneralLinearCoordinate.universalDeterminant
    GeneralLinearCoordinate.universalMatrix
  rw [Matrix.det_fin_two]
  rfl

noncomputable def toPolynomialPresentation : P K ≃ₐ[K]
    Polynomial (MvPolynomial (Fin 3) K) := by
  let eidx : (Fin 2 × Fin 2) ≃ Fin 4 := {
    toFun := fun ij => if ij = (1, 1) then 0 else if ij = (0, 0) then 1
      else if ij = (0, 1) then 2 else 3
    invFun := fun i => if i = 0 then (1, 1) else if i = 1 then (0, 0)
      else if i = 2 then (0, 1) else (1, 0)
    left_inv := by intro ij; fin_cases ij <;> simp
    right_inv := by intro i; fin_cases i <;> simp }
  exact (MvPolynomial.renameEquiv K eidx).trans (MvPolynomial.finSuccEquiv K 3)

theorem toPolynomialPresentation_entry (ij : Fin 2 × Fin 2) :
    toPolynomialPresentation K (MvPolynomial.X ij) =
      (match ij with
      | (0, 0) => Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 3) K)
      | (0, 1) => Polynomial.C (MvPolynomial.X 1 : MvPolynomial (Fin 3) K)
      | (1, 0) => Polynomial.C (MvPolynomial.X 2 : MvPolynomial (Fin 3) K)
      | (1, 1) => Polynomial.X) := by
  -- Mathlib v4.34: rewrite `rename` on a variable directly.
  fin_cases ij
  · rw [toPolynomialPresentation, AlgEquiv.trans_apply,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X']
    exact Fin.cases_succ (0 : Fin 3)
  · rw [toPolynomialPresentation, AlgEquiv.trans_apply,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X']
    exact Fin.cases_succ (1 : Fin 3)
  · rw [toPolynomialPresentation, AlgEquiv.trans_apply,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X']
    exact Fin.cases_succ (2 : Fin 3)
  · rw [toPolynomialPresentation, AlgEquiv.trans_apply,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X']
    exact Fin.cases_zero

noncomputable def polynomialDetRel : Polynomial (MvPolynomial (Fin 3) K) :=
  Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
    Polynomial.C (-(MvPolynomial.X 1 * MvPolynomial.X 2 + 1))

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
theorem toPolynomialPresentation_detRel :
    toPolynomialPresentation K (D K - 1) = polynomialDetRel K := by
  rw [detP_eq_entry_formula, polynomialDetRel, map_sub, map_sub, map_mul,
    map_mul, map_one, toPolynomialPresentation_entry,
    toPolynomialPresentation_entry, toPolynomialPresentation_entry,
    toPolynomialPresentation_entry]
  simp only [map_neg, map_add, Polynomial.C_neg, Polynomial.C_add,
    Polynomial.C_mul, Polynomial.C_1]
  ring

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
theorem x0_not_dvd_q : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ∣
    MvPolynomial.X 1 * MvPolynomial.X 2 + 1 := by
  let killFirst : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) K :=
    MvPolynomial.eval₂Hom (algebraMap K (MvPolynomial (Fin 2) K))
      (Fin.cases 0 (fun i => MvPolynomial.X i))
  have hx0 : killFirst (MvPolynomial.X 0) = 0 := by
    change MvPolynomial.eval₂Hom (algebraMap K (MvPolynomial (Fin 2) K))
      (Fin.cases 0 (fun i => MvPolynomial.X i)) (MvPolynomial.X 0) = 0
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hx1 : killFirst (MvPolynomial.X 1) = MvPolynomial.X 0 := by
    change MvPolynomial.eval₂Hom (algebraMap K (MvPolynomial (Fin 2) K))
      (Fin.cases 0 (fun i => MvPolynomial.X i)) (MvPolynomial.X 1) = MvPolynomial.X 0
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hx2 : killFirst (MvPolynomial.X 2) = MvPolynomial.X 1 := by
    change MvPolynomial.eval₂Hom (algebraMap K (MvPolynomial (Fin 2) K))
      (Fin.cases 0 (fun i => MvPolynomial.X i)) (MvPolynomial.X 2) = MvPolynomial.X 1
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  intro h
  obtain ⟨r, hr⟩ := h
  have hmap := congrArg killFirst hr
  have hq : killFirst (MvPolynomial.X 1 * MvPolynomial.X 2 + 1) ≠ 0 := by
    intro hzero
    rw [map_add, map_mul, hx1, hx2, map_one] at hzero
    have hzero' := congrArg
      (MvPolynomial.eval₂Hom (algebraMap K K) (fun _ : Fin 2 => (0 : K))) hzero
    simpa using! hzero'
  apply hq
  calc
    killFirst (MvPolynomial.X 1 * MvPolynomial.X 2 + 1) =
        killFirst (MvPolynomial.X 0 * r) := hmap
    _ = killFirst (MvPolynomial.X 0) * killFirst r := map_mul _ _ _
    _ = 0 := by rw [hx0, zero_mul]

theorem polynomialDetRel_prime : Prime (polynomialDetRel K) := by
  apply Irreducible.prime
  apply Polynomial.irreducible_C_mul_X_add_C
  · exact MvPolynomial.X_ne_zero _
  · exact ((MvPolynomial.X_prime (i := (0 : Fin 3))).irreducible
      |>.isRelPrime_iff_not_dvd.mpr (x0_not_dvd_q K)).neg_right

set_option maxHeartbeats 200000 in
theorem hypersurfaceIdeal_isPrime : (hypersurfaceIdeal K).IsPrime := by
  have hpoly : polynomialDetRel K ≠ 0 := (polynomialDetRel_prime K).ne_zero
  letI : (Ideal.span {polynomialDetRel K} :
      Ideal (Polynomial (MvPolynomial (Fin 3) K))).IsPrime :=
    (Ideal.span_singleton_prime hpoly).mpr (polynomialDetRel_prime K)
  have hmap : Ideal.map (toPolynomialPresentation K : P K →+* Polynomial (MvPolynomial (Fin 3) K)) (hypersurfaceIdeal K) =
      Ideal.span {polynomialDetRel K} := by
    rw [hypersurfaceIdeal, Ideal.map_span, Set.image_singleton]
    erw [toPolynomialPresentation_detRel]
  have hcomap : Ideal.comap (toPolynomialPresentation K : P K →+* Polynomial (MvPolynomial (Fin 3) K))
      (Ideal.span {polynomialDetRel K}) = hypersurfaceIdeal K := by
    rw [← hmap, Ideal.comap_map_of_surjective (toPolynomialPresentation K : P K →+* Polynomial (MvPolynomial (Fin 3) K))
      (toPolynomialPresentation K).surjective,
      Ideal.comap_bot_of_injective (toPolynomialPresentation K : P K →+* Polynomial (MvPolynomial (Fin 3) K))
        (toPolynomialPresentation K).injective, sup_bot_eq]
  rw [← hcomap]
  exact Ideal.comap_isPrime (K := Ideal.span {polynomialDetRel K}) (toPolynomialPresentation K : P K →+* Polynomial (MvPolynomial (Fin 3) K))

noncomputable def polynomialToSpecial : P K →ₐ[K] S K :=
  (specialLinear K).ideal.mkAlgHom.comp
    (IsScalarTower.toAlgHom K (P K) (C K))

theorem polynomialToSpecial_det_sub_one :
    polynomialToSpecial K (D K - 1) = 0 := by
  change (specialLinear K).ideal.mkAlgHom
      ((IsScalarTower.toAlgHom K (P K) (C K)) (D K - 1)) = 0
  simpa only [map_sub, map_one] using!
    (specialLinear K).ideal.mkAlgHom_eq_zero
      (determinantElement_sub_one_mem_specialLinearIdeal K)

noncomputable def quotientToSpecial :
    P K ⧸ hypersurfaceIdeal K →ₐ[K] S K :=
  Ideal.Quotient.liftₐ (hypersurfaceIdeal K) (polynomialToSpecial K) (by
    have hker : hypersurfaceIdeal K ≤
        Ideal.comap (polynomialToSpecial K) (⊥ : Ideal (S K)) := by
      rw [hypersurfaceIdeal, Ideal.span_le]
      rintro x rfl
      change polynomialToSpecial K (D K - 1) = 0
      exact polynomialToSpecial_det_sub_one K
    intro a ha
    exact hker ha)

noncomputable def polynomialToQuotient :
    P K →ₐ[K] (P K ⧸ hypersurfaceIdeal K) :=
  Ideal.Quotient.mkₐ K (hypersurfaceIdeal K)

theorem polynomialToQuotient_det :
    polynomialToQuotient K (D K) = 1 := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
  exact Ideal.mem_span_singleton_self (D K - 1)

noncomputable def coordinateToQuotient :
    C K →ₐ[K] (P K ⧸ hypersurfaceIdeal K) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (D K))
    (f := polynomialToQuotient K) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow, polynomialToQuotient_det]
      exact (isUnit_one : IsUnit (1 : P K ⧸ hypersurfaceIdeal K)).pow n)

@[simp] theorem coordinateToQuotient_algebraMap (p : P K) :
    coordinateToQuotient K (algebraMap (P K) (C K) p) =
      polynomialToQuotient K p := by
  exact IsLocalization.lift_eq _ p

theorem coordinateToQuotient_det_sub_one :
    coordinateToQuotient K (determinantElement K - 1) = 0 := by
  rw [map_sub]
  have hdet : coordinateToQuotient K (determinantElement K) = 1 := by
    change coordinateToQuotient K
        (algebraMap (P K) (C K) (D K)) = 1
    rw [coordinateToQuotient_algebraMap, polynomialToQuotient_det]
  rw [hdet, map_one, sub_self]

noncomputable def specialToQuotient :
    S K →ₐ[K] (P K ⧸ hypersurfaceIdeal K) :=
  Ideal.Quotient.liftₐ ((specialLinear K).ideal.toIdeal)
    (coordinateToQuotient K) (by
      have hker : determinantSpanIdeal K ≤
          Ideal.comap (coordinateToQuotient K)
            (⊥ : Ideal (P K ⧸ hypersurfaceIdeal K)) := by
        rw [determinantSpanIdeal, Ideal.span_le]
        rintro x rfl
        change coordinateToQuotient K (determinantElement K - 1) = 0
        exact coordinateToQuotient_det_sub_one K
      rw [specialLinearIdeal_eq_determinantSpanIdeal]
      intro a ha
      exact hker ha)

@[simp] theorem quotientToSpecial_mk (p : P K) :
    quotientToSpecial K (Ideal.Quotient.mkₐ K (hypersurfaceIdeal K) p) =
      polynomialToSpecial K p := by
  exact Ideal.Quotient.lift_mk _ _ _

@[simp] theorem specialToQuotient_mk (x : C K) :
    specialToQuotient K
        ((specialLinear K).ideal.mkAlgHom x) =
      coordinateToQuotient K x := by
  exact Ideal.Quotient.lift_mk _ _ _

theorem quotientToSpecial_comp_specialToQuotient :
    (quotientToSpecial K).comp (specialToQuotient K) =
      AlgHom.id K (S K) := by
  apply Ideal.Quotient.algHom_ext K
  apply AlgHom.ext
  intro x
  apply GeneralLinearCoordinate.coordinate_ext_apply (Fin 2) K
  intro p
  change quotientToSpecial K
      (specialToQuotient K
        ((specialLinear K).ideal.mkAlgHom
          (algebraMap (P K) (C K) p))) =
    (specialLinear K).ideal.mkAlgHom (algebraMap (P K) (C K) p)
  rw [specialToQuotient_mk, coordinateToQuotient_algebraMap]
  change quotientToSpecial K
      (Ideal.Quotient.mkₐ K (hypersurfaceIdeal K) p) = _
  rw [quotientToSpecial_mk]
  rfl

theorem specialToQuotient_comp_quotientToSpecial :
    (specialToQuotient K).comp (quotientToSpecial K) =
      AlgHom.id K (P K ⧸ hypersurfaceIdeal K) := by
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  intro ij
  simp only [AlgHom.coe_comp, Function.comp_apply, quotientToSpecial_mk,
    polynomialToSpecial, specialToQuotient_mk]
  change coordinateToQuotient K
      (algebraMap (P K) (C K) (MvPolynomial.X ij)) = _
  rw [coordinateToQuotient_algebraMap]
  rfl

noncomputable def specialLinearPresentation :
    (P K ⧸ hypersurfaceIdeal K) ≃ₐ[K] S K :=
  AlgEquiv.ofAlgHom (quotientToSpecial K) (specialToQuotient K)
    (by exact quotientToSpecial_comp_specialToQuotient K)
    (by exact specialToQuotient_comp_quotientToSpecial K)

/- The actual represented `SL₂` coordinate algebra is a domain.  This is
   transported from the prime determinant hypersurface presentation rather
   than inferred from pointwise matrix identities. -/
theorem specialLinearCoord_isDomain : IsDomain (S K) := by
  letI : (hypersurfaceIdeal K).IsPrime := hypersurfaceIdeal_isPrime K
  exact MulEquiv.isDomain (P K ⧸ hypersurfaceIdeal K)
    (specialLinearPresentation K).symm.toRingEquiv.toMulEquiv

theorem mem_specialLinear_points_iff {A : Type} [CommRing A] [Algebra K A]
    (g : (GeneralLinearCoordinate.affineGroup (Fin 2) K).Points A) :
    g ∈ (specialLinear K).points A ↔
      AffineGroupHopf.Hom.pointsMap (A := A) (determinant K) g = 1 :=
  AffineGroupHopf.Hom.mem_kernel_points_iff (determinant K) g

/-! ## The two represented root subgroups inside `SL₂` -/

/-- The standard upper-unipotent root has determinant one in the represented
coordinate algebra. -/
theorem upperRoot_determinantElement :
    GL2SplitReductive.upperRoot (R := K) (determinantElement K) = 1 := by
  rw [determinantElement]
  change GL2SplitReductive.upperPullback
    (algebraMap (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) K) (C K)
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) K)) = 1
  rw [GL2SplitReductive.upperPullback,
    GeneralLinearCoordinate.pointOfMatrix_algebraMap,
    GeneralLinearCoordinate.polynomialEval_universalDeterminant]
  change Matrix.det GL2SplitReductive.upperUnipotentMatrix = 1
  rw [Matrix.det_fin_two]
  simp [GL2SplitReductive.upperUnipotentMatrix]

/-- The standard lower-unipotent root has determinant one in the represented
coordinate algebra. -/
theorem lowerRoot_determinantElement :
    GL2SplitReductive.lowerRoot (R := K) (determinantElement K) = 1 := by
  rw [determinantElement]
  change GL2SplitReductive.lowerPullback
    (algebraMap (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) K) (C K)
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) K)) = 1
  rw [GL2SplitReductive.lowerPullback,
    GeneralLinearCoordinate.pointOfMatrix_algebraMap,
    GeneralLinearCoordinate.polynomialEval_universalDeterminant]
  change Matrix.det GL2SplitReductive.lowerUnipotentMatrix = 1
  rw [Matrix.det_fin_two]
  simp [GL2SplitReductive.lowerUnipotentMatrix]

theorem upperRoot_determinantUnit :
    Units.map (GL2SplitReductive.upperRoot (R := K)).toMonoidHom
      (determinantUnit K) = 1 := by
  apply Units.ext
  change GL2SplitReductive.upperRoot (R := K) (determinantUnit K : C K) = 1
  rw [determinantUnit_val, upperRoot_determinantElement]

theorem lowerRoot_determinantUnit :
    Units.map (GL2SplitReductive.lowerRoot (R := K)).toMonoidHom
      (determinantUnit K) = 1 := by
  apply Units.ext
  change GL2SplitReductive.lowerRoot (R := K) (determinantUnit K : C K) = 1
  rw [determinantUnit_val, lowerRoot_determinantElement]

/-- On the upper root, the determinant character is the identity section of
`G_m`; equivalently every algebra-valued upper-unipotent point has determinant
one. -/
theorem upperRoot_comp_determinant :
    (GL2SplitReductive.upperRoot (R := K)).toSchemeHom.comp
        (determinantAlgHom K) =
      (Algebra.ofId K (Polynomial K)).comp
        (Bialgebra.counitAlgHom K (LaurentPolynomial K)) := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  rw [show AddMonoidAlgebra.single n (1 : K) = LaurentPolynomial.T n by rfl]
  change GL2SplitReductive.upperRoot (R := K)
      (determinantAlgHom K (LaurentPolynomial.T n)) =
    algebraMap K (Polynomial K)
      ((Bialgebra.counitAlgHom K (LaurentPolynomial K))
        (LaurentPolynomial.T n))
  rw [determinantAlgHom_T]
  rw [show GL2SplitReductive.upperRoot (R := K)
      (((determinantUnit K) ^ n : (C K)ˣ) : C K) =
      ((Units.map (GL2SplitReductive.upperRoot (R := K)).toMonoidHom
        ((determinantUnit K) ^ n) :
          (AdditiveGroupCoordinate.affineGroup K).Coordˣ) :
            (AdditiveGroupCoordinate.affineGroup K).Coord) by rfl,
    map_zpow, upperRoot_determinantUnit, one_zpow]
  change (1 : Polynomial K) = algebraMap K (Polynomial K)
    (Coalgebra.counit (R := K) (A := LaurentPolynomial K)
      (LaurentPolynomial.T n))
  rw [LaurentPolynomial.counit_T]
  simp

/-- On the lower root, the determinant character is the identity section of
`G_m`. -/
theorem lowerRoot_comp_determinant :
    (GL2SplitReductive.lowerRoot (R := K)).toSchemeHom.comp
        (determinantAlgHom K) =
      (Algebra.ofId K (Polynomial K)).comp
        (Bialgebra.counitAlgHom K (LaurentPolynomial K)) := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  rw [show AddMonoidAlgebra.single n (1 : K) = LaurentPolynomial.T n by rfl]
  change GL2SplitReductive.lowerRoot (R := K)
      (determinantAlgHom K (LaurentPolynomial.T n)) =
    algebraMap K (Polynomial K)
      ((Bialgebra.counitAlgHom K (LaurentPolynomial K))
        (LaurentPolynomial.T n))
  rw [determinantAlgHom_T]
  rw [show GL2SplitReductive.lowerRoot (R := K)
      (((determinantUnit K) ^ n : (C K)ˣ) : C K) =
      ((Units.map (GL2SplitReductive.lowerRoot (R := K)).toMonoidHom
        ((determinantUnit K) ^ n) :
          (AdditiveGroupCoordinate.affineGroup K).Coordˣ) :
            (AdditiveGroupCoordinate.affineGroup K).Coord) by rfl,
    map_zpow, lowerRoot_determinantUnit, one_zpow]
  change (1 : Polynomial K) = algebraMap K (Polynomial K)
    (Coalgebra.counit (R := K) (A := LaurentPolynomial K)
      (LaurentPolynomial.T n))
  rw [LaurentPolynomial.counit_T]
  simp

theorem upperRoot_kills_specialLinearIdeal
    (a : C K) (ha : a ∈ (specialLinear K).ideal.toIdeal) :
    GL2SplitReductive.upperRoot (R := K) a = 0 := by
  rw [specialLinear, AffineGroupHopf.Hom.kernel_ideal,
    AffineGroupHopf.Hom.kernelIdeal_toIdeal] at ha
  have hle : Ideal.map (RingHomClass.toRingHom (determinant K))
      (HopfIdeal.augmentationIdeal K (LaurentPolynomial K)) ≤
      RingHom.ker (RingHomClass.toRingHom (GL2SplitReductive.upperRoot (R := K))) := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hx0 := HopfIdeal.mem_augmentationIdeal.mp hx
    have hcomp := AlgHom.congr_fun (upperRoot_comp_determinant K) x
    change GL2SplitReductive.upperRoot (R := K) (determinantAlgHom K x) =
      algebraMap K (Polynomial K) (Coalgebra.counit (R := K) x) at hcomp
    rw [hx0, map_zero] at hcomp
    simpa [determinant] using! hcomp
  exact hle ha

theorem lowerRoot_kills_specialLinearIdeal
    (a : C K) (ha : a ∈ (specialLinear K).ideal.toIdeal) :
    GL2SplitReductive.lowerRoot (R := K) a = 0 := by
  rw [specialLinear, AffineGroupHopf.Hom.kernel_ideal,
    AffineGroupHopf.Hom.kernelIdeal_toIdeal] at ha
  have hle : Ideal.map (RingHomClass.toRingHom (determinant K))
      (HopfIdeal.augmentationIdeal K (LaurentPolynomial K)) ≤
      RingHom.ker (RingHomClass.toRingHom (GL2SplitReductive.lowerRoot (R := K))) := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hx0 := HopfIdeal.mem_augmentationIdeal.mp hx
    have hcomp := AlgHom.congr_fun (lowerRoot_comp_determinant K) x
    change GL2SplitReductive.lowerRoot (R := K) (determinantAlgHom K x) =
      algebraMap K (Polynomial K) (Coalgebra.counit (R := K) x) at hcomp
    rw [hx0, map_zero] at hcomp
    simpa [determinant] using! hcomp
  exact hle ha

/-- The represented upper root factored through the actual determinant kernel
`SL₂/K`. -/
noncomputable def upperRootInSpecialLinear :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K)
      (specialLinear K).toAffineGroup :=
  (specialLinear K).factorMap (GL2SplitReductive.upperRoot (R := K))
    (upperRoot_kills_specialLinearIdeal K)

/-- The represented lower root factored through the actual determinant kernel
`SL₂/K`. -/
noncomputable def lowerRootInSpecialLinear :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup K)
      (specialLinear K).toAffineGroup :=
  (specialLinear K).factorMap (GL2SplitReductive.lowerRoot (R := K))
    (lowerRoot_kills_specialLinearIdeal K)

theorem specialLinear_inclusion_comp_upperRoot :
    AffineGroupHopf.Hom.comp (specialLinear K).inclusion
      (upperRootInSpecialLinear K) = GL2SplitReductive.upperRoot (R := K) := by
  exact (specialLinear K).inclusion_comp_factorMap
    (GL2SplitReductive.upperRoot (R := K))
    (upperRoot_kills_specialLinearIdeal K)

theorem specialLinear_inclusion_comp_lowerRoot :
    AffineGroupHopf.Hom.comp (specialLinear K).inclusion
      (lowerRootInSpecialLinear K) = GL2SplitReductive.lowerRoot (R := K) := by
  exact (specialLinear K).inclusion_comp_factorMap
    (GL2SplitReductive.lowerRoot (R := K))
    (lowerRoot_kills_specialLinearIdeal K)

/-! ## The represented coroot inside `SL₂` -/

/-- The universal matrix `diag(T,T⁻¹)` for the standard coroot. -/
noncomputable def corootMatrix :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial K) :=
  !![LaurentPolynomial.T 1, 0;
     0, LaurentPolynomial.T (-1)]

theorem corootMatrix_det : Matrix.det (corootMatrix K) = 1 := by
  rw [Matrix.det_fin_two]
  change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) - 0 * 0 = 1
  rw [zero_mul, sub_zero, ← LaurentPolynomial.T_add]
  norm_num

noncomputable def corootMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial K) :=
  Matrix.GeneralLinearGroup.mk'' (corootMatrix K) (by
    rw [corootMatrix_det]
    exact isUnit_one)

noncomputable def corootPullback : C K →ₐ[K] LaurentPolynomial K :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) K (corootMatrixUnit K)

@[simp] theorem corootPullback_entry (i j : Fin 2) :
    corootPullback K (GeneralLinearCoordinate.entry (Fin 2) K i j) =
      if i = j then if i = 0 then LaurentPolynomial.T 1
      else LaurentPolynomial.T (-1) else 0 := by
  rw [corootPullback, GeneralLinearCoordinate.pointOfMatrix_entry]
  change corootMatrix K i j = _
  fin_cases i <;> fin_cases j <;> simp [corootMatrix]

theorem corootPullback_counit :
    (Bialgebra.counitAlgHom K (LaurentPolynomial K)).comp (corootPullback K) =
      GeneralLinearCoordinate.counitAlgHom (Fin 2) K := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearCoordinate.counitAlgHom_entry]

theorem corootPullback_comul :
    (Algebra.TensorProduct.map (corootPullback K) (corootPullback K)).comp
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) K) =
      (Bialgebra.comulAlgHom K (LaurentPolynomial K)).comp
        (corootPullback K) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearCoordinate.comulAlgHom_entry, Fin.sum_univ_two]

/-- The standard represented coroot `Gₘ → GL₂`, `t ↦ diag(t,t⁻¹)`. -/
noncomputable def coroot :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K)
      (GeneralLinearCoordinate.affineGroup (Fin 2) K) :=
  BialgHom.ofAlgHom (corootPullback K) (corootPullback_counit K)
    (corootPullback_comul K)

@[simp] theorem coroot_entry (i j : Fin 2) :
    coroot K (GeneralLinearCoordinate.entry (Fin 2) K i j) =
      if i = j then if i = 0 then LaurentPolynomial.T 1
      else LaurentPolynomial.T (-1) else 0 :=
  corootPullback_entry K i j

theorem coroot_determinantElement :
    coroot K (determinantElement K) = 1 := by
  rw [determinantElement]
  change corootPullback K
    (algebraMap (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) K) (C K)
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) K)) = 1
  rw [corootPullback, GeneralLinearCoordinate.pointOfMatrix_algebraMap,
    GeneralLinearCoordinate.polynomialEval_universalDeterminant]
  change Matrix.det (corootMatrix K) = 1
  exact corootMatrix_det K

theorem coroot_determinantUnit :
    Units.map (coroot K).toMonoidHom (determinantUnit K) = 1 := by
  apply Units.ext
  change coroot K (determinantUnit K : C K) = 1
  rw [determinantUnit_val, coroot_determinantElement]

theorem coroot_comp_determinant :
    (coroot K).toSchemeHom.comp (determinantAlgHom K) =
      (Algebra.ofId K (LaurentPolynomial K)).comp
        (Bialgebra.counitAlgHom K (LaurentPolynomial K)) := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  rw [show AddMonoidAlgebra.single n (1 : K) = LaurentPolynomial.T n by rfl]
  change coroot K (determinantAlgHom K (LaurentPolynomial.T n)) =
    algebraMap K (LaurentPolynomial K)
      ((Bialgebra.counitAlgHom K (LaurentPolynomial K))
        (LaurentPolynomial.T n))
  rw [determinantAlgHom_T]
  rw [show coroot K (((determinantUnit K) ^ n : (C K)ˣ) : C K) =
      ((Units.map (coroot K).toMonoidHom ((determinantUnit K) ^ n) :
        (AffineGroupHopf.multiplicativeGroup K).Coordˣ) :
          (AffineGroupHopf.multiplicativeGroup K).Coord) by rfl,
    map_zpow, coroot_determinantUnit, one_zpow]
  change (1 : LaurentPolynomial K) = algebraMap K (LaurentPolynomial K)
    (Coalgebra.counit (R := K) (A := LaurentPolynomial K)
      (LaurentPolynomial.T n))
  rw [LaurentPolynomial.counit_T]
  simp

theorem coroot_kills_specialLinearIdeal
    (a : C K) (ha : a ∈ (specialLinear K).ideal.toIdeal) :
    coroot K a = 0 := by
  rw [specialLinear, AffineGroupHopf.Hom.kernel_ideal,
    AffineGroupHopf.Hom.kernelIdeal_toIdeal] at ha
  have hle : Ideal.map (RingHomClass.toRingHom (determinant K))
      (HopfIdeal.augmentationIdeal K (LaurentPolynomial K)) ≤
      RingHom.ker (RingHomClass.toRingHom (coroot K)) := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hx0 := HopfIdeal.mem_augmentationIdeal.mp hx
    have hcomp := AlgHom.congr_fun (coroot_comp_determinant K) x
    change coroot K (determinantAlgHom K x) =
      algebraMap K (LaurentPolynomial K) (Coalgebra.counit (R := K) x) at hcomp
    rw [hx0, map_zero] at hcomp
    simpa [determinant] using! hcomp
  exact hle ha

/-- The represented coroot factored through the actual determinant kernel. -/
noncomputable def corootInSpecialLinear :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K)
      (specialLinear K).toAffineGroup :=
  (specialLinear K).factorMap (coroot K)
    (coroot_kills_specialLinearIdeal K)

theorem specialLinear_inclusion_comp_coroot :
    AffineGroupHopf.Hom.comp (specialLinear K).inclusion
      (corootInSpecialLinear K) = coroot K := by
  exact (specialLinear K).inclusion_comp_factorMap
    (coroot K) (coroot_kills_specialLinearIdeal K)

/-! ## The Weyl/coroot relation on represented points -/

section PointRelations

variable {A : Type} [CommRing A] [Algebra K A]

noncomputable def additivePoint (x : A) :
    (AdditiveGroupCoordinate.affineGroup K).Points A :=
  AffineGroupHopf.Points.ofAlgHom (Polynomial.aeval x)

noncomputable def multiplicativePointAlgHom (t : Aˣ) :
    LaurentPolynomial K →ₐ[K] A where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap K A) t
  commutes' r := LaurentPolynomial.eval₂_C (algebraMap K A) t r

noncomputable def multiplicativePoint (t : Aˣ) :
    (AffineGroupHopf.multiplicativeGroup K).Points A :=
  AffineGroupHopf.Points.ofAlgHom (multiplicativePointAlgHom K t)

noncomputable def upperPointMatrix (x : A) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk'' !![1, x; 0, 1] (by
    rw [Matrix.det_fin_two]
    simp)

noncomputable def lowerPointMatrix (x : A) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk'' !![1, 0; x, 1] (by
    rw [Matrix.det_fin_two]
    simp)

noncomputable def corootPointMatrix (t : Aˣ) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk''
    !![(t : A), 0; 0, ((t⁻¹ : Aˣ) : A)] (by
      rw [Matrix.det_fin_two]
      simp)

theorem upperRoot_point_matrix (x : A) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (GL2SplitReductive.upperRoot (R := K)) (additivePoint K x)) =
      upperPointMatrix x := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change additivePoint K x
      (GL2SplitReductive.upperRoot (R := K)
        (GeneralLinearCoordinate.entry (Fin 2) K i j)) = _
  rw [GL2SplitReductive.upperRoot_entry]
  fin_cases i <;> fin_cases j <;>
    change (Polynomial.aeval x) _ = _ <;>
    simp [upperPointMatrix]

theorem lowerRoot_point_matrix (x : A) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K
      (AffineGroupHopf.Hom.pointsMap (A := A)
        (GL2SplitReductive.lowerRoot (R := K)) (additivePoint K x)) =
      lowerPointMatrix x := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change additivePoint K x
      (GL2SplitReductive.lowerRoot (R := K)
        (GeneralLinearCoordinate.entry (Fin 2) K i j)) = _
  rw [GL2SplitReductive.lowerRoot_entry]
  fin_cases i <;> fin_cases j <;>
    change (Polynomial.aeval x) _ = _ <;>
    simp [lowerPointMatrix]

theorem coroot_point_matrix (t : Aˣ) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K
      (AffineGroupHopf.Hom.pointsMap (A := A) (coroot K)
        (multiplicativePoint K t)) = corootPointMatrix t := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change multiplicativePoint K t
      (coroot K (GeneralLinearCoordinate.entry (Fin 2) K i j)) = _
  rw [coroot_entry]
  fin_cases i <;> fin_cases j <;>
    change multiplicativePointAlgHom K t _ = _ <;>
    simp [multiplicativePointAlgHom, corootPointMatrix,
      LaurentPolynomial.eval₂_T]

/-! ## Coroot conjugation on the two represented root subgroups -/

/-- Conjugation by the represented coroot has weight `2` on the upper root.
The final factor is the coroot evaluated at `t⁻¹`, i.e. the inverse
coroot point. -/
theorem coroot_conjugates_upper_matrix (t : Aˣ) (x : A) :
    corootPointMatrix t * upperPointMatrix x * corootPointMatrix (t⁻¹) =
      upperPointMatrix ((t : A) ^ 2 * x) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upperPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Conjugation by the represented coroot has weight `-2` on the lower root. -/
theorem coroot_conjugates_lower_matrix (t : Aˣ) (x : A) :
    corootPointMatrix t * lowerPointMatrix x * corootPointMatrix (t⁻¹) =
      lowerPointMatrix (((t⁻¹ : Aˣ) : A) ^ 2 * x) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The matrix calculation behind the opposite-root Gauss decomposition.  On
the principal locus where `1 + u * v` is a unit, the product of the upper and
lower root points factors through the lower root, the coroot, and the upper
root. -/
theorem opposite_root_gauss_matrix_of_unit
    (u v : A) (s : Aˣ) (hs : (s : A) = 1 + u * v) :
    upperPointMatrix u * lowerPointMatrix v =
      lowerPointMatrix (v * ((s⁻¹ : Aˣ) : A)) *
        corootPointMatrix s *
        upperPointMatrix (u * ((s⁻¹ : Aˣ) : A)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simp [upperPointMatrix, lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    exact hs.symm
  · simp [upperPointMatrix, lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    calc
      u = ((s : A) * ((s⁻¹ : Aˣ) : A)) * u := by
        rw [Units.mul_inv, one_mul]
      _ = (s : A) * (u * ((s⁻¹ : Aˣ) : A)) := by ring
  · simp [upperPointMatrix, lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
  · simp [upperPointMatrix, lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    calc
      1 = (1 + u * v) * ((s⁻¹ : Aˣ) : A) := by
        rw [← hs, Units.mul_inv]
      _ = v * (u * ((s⁻¹ : Aˣ) : A)) + ((s⁻¹ : Aˣ) : A) := by ring

/-- The opposite-root Gauss decomposition on the unit locus
`D(1 + u * v)`. -/
theorem opposite_root_gauss_matrix
    (u v : A) (huv : IsUnit (1 + u * v)) :
    upperPointMatrix u * lowerPointMatrix v =
      lowerPointMatrix (v * ((huv.unit⁻¹ : Aˣ) : A)) *
        corootPointMatrix huv.unit *
        upperPointMatrix (u * ((huv.unit⁻¹ : Aˣ) : A)) := by
  exact opposite_root_gauss_matrix_of_unit u v huv.unit huv.unit_spec

/-- The matrix calculation behind the rank-one identity
`xα(t) x-α(-t⁻¹) xα(t) = αˇ(t) xα(1) x-α(-1) xα(1)`. -/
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
    simp [upperPointMatrix, lowerPointMatrix, corootPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def upperImagePoint (x : A) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) K).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A)
    (GL2SplitReductive.upperRoot (R := K)) (additivePoint K x)

noncomputable def lowerImagePoint (x : A) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) K).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A)
    (GL2SplitReductive.lowerRoot (R := K)) (additivePoint K x)

noncomputable def corootImagePoint (t : Aˣ) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) K).Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) (coroot K)
    (multiplicativePoint K t)

theorem upperImagePoint_matrix (x : A) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K
      (upperImagePoint K x) = upperPointMatrix x :=
  upperRoot_point_matrix K x

theorem lowerImagePoint_matrix (x : A) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K
      (lowerImagePoint K x) = lowerPointMatrix x :=
  lowerRoot_point_matrix K x

theorem corootImagePoint_matrix (t : Aˣ) :
    GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K
      (corootImagePoint K t) = corootPointMatrix t :=
  coroot_point_matrix K t

/-- The upper-root coroot-conjugation identity on actual represented
`GL₂(A)` points. -/
theorem coroot_conjugates_upper_points (t : Aˣ) (x : A) :
    corootImagePoint K t * upperImagePoint K x * corootImagePoint K (t⁻¹) =
      upperImagePoint K ((t : A) ^ 2 * x) := by
  apply (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K).injective
  rw [GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [upperImagePoint_matrix, corootImagePoint_matrix]
  exact coroot_conjugates_upper_matrix t x

/-- The lower-root coroot-conjugation identity on actual represented
`GL₂(A)` points. -/
theorem coroot_conjugates_lower_points (t : Aˣ) (x : A) :
    corootImagePoint K t * lowerImagePoint K x * corootImagePoint K (t⁻¹) =
      lowerImagePoint K (((t⁻¹ : Aˣ) : A) ^ 2 * x) := by
  apply (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K).injective
  rw [GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [lowerImagePoint_matrix, corootImagePoint_matrix]
  exact coroot_conjugates_lower_matrix t x

/-- The opposite-root Gauss decomposition on actual represented `GL₂(A)`
points over the locus where `1 + u * v` is a unit. -/
theorem opposite_root_gauss_points
    (u v : A) (huv : IsUnit (1 + u * v)) :
    upperImagePoint K u * lowerImagePoint K v =
      lowerImagePoint K (v * ((huv.unit⁻¹ : Aˣ) : A)) *
        corootImagePoint K huv.unit *
        upperImagePoint K (u * ((huv.unit⁻¹ : Aˣ) : A)) := by
  apply (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K).injective
  rw [GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [upperImagePoint_matrix, lowerImagePoint_matrix,
    corootImagePoint_matrix]
  exact opposite_root_gauss_matrix u v huv

/-- The Weyl/coroot identity as an equality of actual `GL₂(A)` points. -/
theorem weyl_coroot_relation_points (t : Aˣ) :
    upperImagePoint K (t : A) *
        lowerImagePoint K (-((t⁻¹ : Aˣ) : A)) *
        upperImagePoint K (t : A) =
      corootImagePoint K t *
        (upperImagePoint K (1 : A) * lowerImagePoint K (-1 : A) *
          upperImagePoint K (1 : A)) := by
  apply (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K).injective
  rw [GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [upperImagePoint_matrix, lowerImagePoint_matrix,
    corootImagePoint_matrix]
  exact weyl_coroot_relation t

noncomputable def upperSpecialLinearPoint (x : A) :
    (specialLinear K).toAffineGroup.Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) (upperRootInSpecialLinear K)
    (additivePoint K x)

noncomputable def lowerSpecialLinearPoint (x : A) :
    (specialLinear K).toAffineGroup.Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) (lowerRootInSpecialLinear K)
    (additivePoint K x)

noncomputable def corootSpecialLinearPoint (t : Aˣ) :
    (specialLinear K).toAffineGroup.Points A :=
  AffineGroupHopf.Hom.pointsMap (A := A) (corootInSpecialLinear K)
    (multiplicativePoint K t)

theorem inclusion_upperSpecialLinearPoint (x : A) :
    AffineGroupHopf.Hom.pointsMap (A := A) (specialLinear K).inclusion
        (upperSpecialLinearPoint K x) = upperImagePoint K x := by
  change AffineGroupHopf.Hom.pointsMap (A := A) (specialLinear K).inclusion
      (AffineGroupHopf.Hom.pointsMap (A := A) (upperRootInSpecialLinear K)
        (additivePoint K x)) = upperImagePoint K x
  rw [← AffineGroupHopf.Hom.pointsMap_comp,
    specialLinear_inclusion_comp_upperRoot]
  rfl

theorem inclusion_lowerSpecialLinearPoint (x : A) :
    AffineGroupHopf.Hom.pointsMap (A := A) (specialLinear K).inclusion
        (lowerSpecialLinearPoint K x) = lowerImagePoint K x := by
  change AffineGroupHopf.Hom.pointsMap (A := A) (specialLinear K).inclusion
      (AffineGroupHopf.Hom.pointsMap (A := A) (lowerRootInSpecialLinear K)
        (additivePoint K x)) = lowerImagePoint K x
  rw [← AffineGroupHopf.Hom.pointsMap_comp,
    specialLinear_inclusion_comp_lowerRoot]
  rfl

theorem inclusion_corootSpecialLinearPoint (t : Aˣ) :
    AffineGroupHopf.Hom.pointsMap (A := A) (specialLinear K).inclusion
        (corootSpecialLinearPoint K t) = corootImagePoint K t := by
  change AffineGroupHopf.Hom.pointsMap (A := A) (specialLinear K).inclusion
      (AffineGroupHopf.Hom.pointsMap (A := A) (corootInSpecialLinear K)
        (multiplicativePoint K t)) = corootImagePoint K t
  rw [← AffineGroupHopf.Hom.pointsMap_comp,
    specialLinear_inclusion_comp_coroot]
  rfl

/-- The matrix of an actual represented `SL₂(A)` point, obtained through the
scheme-theoretic closed-subgroup inclusion into represented `GL₂`. -/
noncomputable def specialLinearMatrix
    (g : (specialLinear K).toAffineGroup.Points A) :
    Matrix.GeneralLinearGroup (Fin 2) A :=
  GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K
    (AffineGroupHopf.Hom.pointsMap (A := A) (specialLinear K).inclusion g)

/-- The matrix of every point of the scheme-theoretic determinant kernel has
determinant one.  The equation is extracted from kernel membership, rather
than imposed as an extra point-level hypothesis. -/
theorem specialLinearMatrix_det
    (g : (specialLinear K).toAffineGroup.Points A) :
    Matrix.det (specialLinearMatrix K g : Matrix (Fin 2) (Fin 2) A) = 1 := by
  let i := AffineGroupHopf.Hom.pointsMap (A := A) (specialLinear K).inclusion g
  have hi_mem : i ∈ (specialLinear K).points A := ⟨g, rfl⟩
  have hdet := (mem_specialLinear_points_iff K i).mp hi_mem
  have hval := congrArg
    (fun q : (AffineGroupHopf.multiplicativeGroup K).Points A =>
      q (LaurentPolynomial.T 1)) hdet
  change i (determinantAlgHom K (LaurentPolynomial.T 1)) =
    algebraMap K A
      (Coalgebra.counit (R := K) (A := LaurentPolynomial K)
        (LaurentPolynomial.T 1)) at hval
  rw [determinantAlgHom_T, zpow_one, determinantUnit_val,
    LaurentPolynomial.counit_T, map_one] at hval
  change Matrix.det
      (GeneralLinearCoordinate.matrixOfPoint (Fin 2) K i) = 1
  rw [GeneralLinearCoordinate.det_matrixOfPoint]
  exact hval

/-- The represented rank-one big-cell factorization.  Over every commutative
`K`-algebra, an actual `SL₂(A)` point whose upper-left entry is a unit lies in
the image of `U⁻ × T × U⁺`, with the three parameters recovered explicitly
from its matrix entries. -/
theorem specialLinear_bigCell_factorization
    (g : (specialLinear K).toAffineGroup.Points A)
    (ha : IsUnit (specialLinearMatrix K g 0 0)) :
    g =
      lowerSpecialLinearPoint K
          (specialLinearMatrix K g 1 0 * ((ha.unit⁻¹ : Aˣ) : A)) *
        corootSpecialLinearPoint K ha.unit *
        upperSpecialLinearPoint K
          (specialLinearMatrix K g 0 1 * ((ha.unit⁻¹ : Aˣ) : A)) := by
  apply (specialLinear K).inclusion_pointsMap_injective A
  apply (GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K).injective
  simp only [map_mul]
  rw [GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul]
  simp only [inclusion_lowerSpecialLinearPoint,
    inclusion_corootSpecialLinearPoint, inclusion_upperSpecialLinearPoint,
    lowerImagePoint_matrix, corootImagePoint_matrix, upperImagePoint_matrix]
  have hmul : specialLinearMatrix K g 0 0 * ((ha.unit⁻¹ : Aˣ) : A) = 1 :=
    (congrArg (fun x : A => x * ((ha.unit⁻¹ : Aˣ) : A))
      ha.unit_spec).symm.trans (Units.mul_inv ha.unit)
  have hinvmul : ((ha.unit⁻¹ : Aˣ) : A) * specialLinearMatrix K g 0 0 = 1 :=
    (congrArg (fun x : A => ((ha.unit⁻¹ : Aˣ) : A) * x)
      ha.unit_spec).symm.trans (Units.inv_mul ha.unit)
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simp [lowerPointMatrix, corootPointMatrix, upperPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    exact ha.unit_spec.symm
  · simp [lowerPointMatrix, corootPointMatrix, upperPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    calc
      specialLinearMatrix K g 0 1 = 1 * specialLinearMatrix K g 0 1 := by rw [one_mul]
      _ = (specialLinearMatrix K g 0 0 * ((ha.unit⁻¹ : Aˣ) : A)) *
            specialLinearMatrix K g 0 1 := by rw [hmul]
      _ = specialLinearMatrix K g 0 0 *
          (specialLinearMatrix K g 0 1 * ((ha.unit⁻¹ : Aˣ) : A)) := by ring
  · simp [lowerPointMatrix, corootPointMatrix, upperPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    calc
      specialLinearMatrix K g 1 0 = specialLinearMatrix K g 1 0 * 1 := by rw [mul_one]
      _ = specialLinearMatrix K g 1 0 *
          (((ha.unit⁻¹ : Aˣ) : A) * specialLinearMatrix K g 0 0) := by rw [hinvmul]
      _ = _ := by ring
  · simp [lowerPointMatrix, corootPointMatrix, upperPointMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    have hdet := specialLinearMatrix_det K g
    rw [Matrix.det_fin_two] at hdet
    have had : specialLinearMatrix K g 0 0 * specialLinearMatrix K g 1 1 =
        1 + specialLinearMatrix K g 0 1 * specialLinearMatrix K g 1 0 := by
      linear_combination hdet
    have hc : specialLinearMatrix K g 1 0 = specialLinearMatrix K g 1 0 *
        (((ha.unit⁻¹ : Aˣ) : A) * specialLinearMatrix K g 0 0) := by
      calc
        specialLinearMatrix K g 1 0 = specialLinearMatrix K g 1 0 * 1 := by rw [mul_one]
        _ = _ := by rw [hinvmul]
    calc
      specialLinearMatrix K g 1 1 = 1 * specialLinearMatrix K g 1 1 := by rw [one_mul]
      _ = (specialLinearMatrix K g 0 0 * ((ha.unit⁻¹ : Aˣ) : A)) *
          specialLinearMatrix K g 1 1 := by rw [hmul]
      _ = (specialLinearMatrix K g 0 0 * specialLinearMatrix K g 1 1) *
          ((ha.unit⁻¹ : Aˣ) : A) := by ring
      _ = (1 + specialLinearMatrix K g 0 1 * specialLinearMatrix K g 1 0) *
          ((ha.unit⁻¹ : Aˣ) : A) := by rw [had]
      _ = specialLinearMatrix K g 1 0 *
            (specialLinearMatrix K g 0 1 * ((ha.unit⁻¹ : Aˣ) : A)) +
          ((ha.unit⁻¹ : Aˣ) : A) := by ring
      _ = (specialLinearMatrix K g 1 0 *
              (((ha.unit⁻¹ : Aˣ) : A) * specialLinearMatrix K g 0 0)) *
            (specialLinearMatrix K g 0 1 * ((ha.unit⁻¹ : Aˣ) : A)) +
          ((ha.unit⁻¹ : Aˣ) : A) := by rw [← hc]
      _ = _ := by ring

/-- The weight-`2` coroot-conjugation relation inside the actual represented
`SL₂/K`. -/
theorem specialLinear_coroot_conjugates_upper (t : Aˣ) (x : A) :
    corootSpecialLinearPoint K t * upperSpecialLinearPoint K x *
        corootSpecialLinearPoint K (t⁻¹) =
      upperSpecialLinearPoint K ((t : A) ^ 2 * x) := by
  apply (specialLinear K).inclusion_pointsMap_injective A
  simp only [map_mul]
  simp only [inclusion_upperSpecialLinearPoint,
    inclusion_corootSpecialLinearPoint]
  exact coroot_conjugates_upper_points K t x

/-- The weight-`-2` coroot-conjugation relation inside the actual represented
`SL₂/K`. -/
theorem specialLinear_coroot_conjugates_lower (t : Aˣ) (x : A) :
    corootSpecialLinearPoint K t * lowerSpecialLinearPoint K x *
        corootSpecialLinearPoint K (t⁻¹) =
      lowerSpecialLinearPoint K (((t⁻¹ : Aˣ) : A) ^ 2 * x) := by
  apply (specialLinear K).inclusion_pointsMap_injective A
  simp only [map_mul]
  simp only [inclusion_lowerSpecialLinearPoint,
    inclusion_corootSpecialLinearPoint]
  exact coroot_conjugates_lower_points K t x

/-- The opposite-root Gauss decomposition inside the actual represented
`SL₂/K`, over the principal unit locus `D(1 + u * v)`. -/
theorem specialLinear_opposite_root_gauss
    (u v : A) (huv : IsUnit (1 + u * v)) :
    upperSpecialLinearPoint K u * lowerSpecialLinearPoint K v =
      lowerSpecialLinearPoint K (v * ((huv.unit⁻¹ : Aˣ) : A)) *
        corootSpecialLinearPoint K huv.unit *
        upperSpecialLinearPoint K (u * ((huv.unit⁻¹ : Aˣ) : A)) := by
  apply (specialLinear K).inclusion_pointsMap_injective A
  simp only [map_mul]
  simp only [inclusion_upperSpecialLinearPoint,
    inclusion_lowerSpecialLinearPoint, inclusion_corootSpecialLinearPoint]
  exact opposite_root_gauss_points K u v huv

/-- The first rank-one relation inside the actual represented `SL₂/K`: the
Weyl word of the represented opposite roots differs from its unit value by
the represented coroot. -/
theorem specialLinear_weyl_coroot_relation (t : Aˣ) :
    upperSpecialLinearPoint K (t : A) *
        lowerSpecialLinearPoint K (-((t⁻¹ : Aˣ) : A)) *
        upperSpecialLinearPoint K (t : A) =
      corootSpecialLinearPoint K t *
        (upperSpecialLinearPoint K (1 : A) *
          lowerSpecialLinearPoint K (-1 : A) *
          upperSpecialLinearPoint K (1 : A)) := by
  apply (specialLinear K).inclusion_pointsMap_injective A
  simp only [map_mul]
  simp only [inclusion_upperSpecialLinearPoint,
    inclusion_lowerSpecialLinearPoint, inclusion_corootSpecialLinearPoint]
  exact weyl_coroot_relation_points K t

end PointRelations

end StandardGL2RankOne
end VasiuICM
