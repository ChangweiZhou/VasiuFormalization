import RequestProject.Concrete.ReductiveGroupScheme
import RequestProject.Concrete.GeneralLinearRootSubgroup
import RequestProject.Vasiu.StandardModularGroupModels
import Mathlib.RingTheory.Localization.FractionRing

namespace VasiuICM

open scoped TensorProduct

namespace GL2SplitReductive

universe u

variable {R : Type u} [CommRing R] [IsDomain R]

noncomputable local instance : HopfAlgebra R
    (GeneralLinearCoordinate.Coordinate (Fin 2) R) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) R

theorem torusCharacter_mul (r : ℕ) (α β : Fin r → ℤ) :
    torusCharacter R r α * torusCharacter R r β =
      torusCharacter R r (α + β) := by
  induction r with
  | zero => simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, torusCharacter]
  | succ r ih =>
      simp only [torusCharacter]
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      rw [← LaurentPolynomial.T_add, ih]
      congr

theorem torusCharacter_neg_mul (r : ℕ) (α : Fin r → ℤ) :
    torusCharacter R r (-α) * torusCharacter R r α = 1 := by
  rw [torusCharacter_mul]
  rw [neg_add_cancel]
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [torusCharacter]
      rw [show (fun i : Fin r => (0 : Fin (r + 1) → ℤ) i.succ) = 0 by rfl,
        ih (0 : Fin r → ℤ)]
      rw [Pi.zero_apply, LaurentPolynomial.T_zero]
      rw [Algebra.TensorProduct.one_def]

theorem torusCharacter_isUnit (r : ℕ) (α : Fin r → ℤ) :
    IsUnit (torusCharacter R r α) := by
  exact isUnit_iff_exists_inv'.mpr
    ⟨torusCharacter R r (-α), torusCharacter_neg_mul r α⟩

theorem torusCharacter_counit (r : ℕ) (α : Fin r → ℤ) :
    Coalgebra.counit (R := R) (torusCharacter R r α) = 1 := by
  induction r with
  | zero => simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, torusCharacter]
  | succ r ih =>
      simp only [torusCharacter]
      change Coalgebra.counit (R := R)
        ((LaurentPolynomial.T (α 0) : LaurentPolynomial R) ⊗ₜ[R]
          torusCharacter R r (fun i => α i.succ)) = 1
      rw [TensorProduct.counit_tmul, LaurentPolynomial.counit_T, ih]
      simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]

theorem torusCharacter_comul (r : ℕ) (α : Fin r → ℤ) :
    Coalgebra.comul (R := R) (torusCharacter R r α) =
      torusCharacter R r α ⊗ₜ[R] torusCharacter R r α := by
  induction r with
  | zero => simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, torusCharacter]
  | succ r ih =>
      simp only [torusCharacter]
      change Coalgebra.comul (R := R)
          ((LaurentPolynomial.T (α 0) : LaurentPolynomial R) ⊗ₜ[R]
            torusCharacter R r (fun i => α i.succ)) = _
      rw [TensorProduct.comul_tmul, LaurentPolynomial.comul_T, ih]
      rfl

theorem torusCharacter_antipode (r : ℕ) (α : Fin r → ℤ) :
    HopfAlgebra.antipode R (torusCharacter R r α) =
      torusCharacter R r (-α) := by
  induction r with
  | zero => simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, torusCharacter]
  | succ r ih =>
      simp only [torusCharacter]
      change HopfAlgebra.antipode R
          ((LaurentPolynomial.T (α 0) : LaurentPolynomial R) ⊗ₜ[R]
            torusCharacter R r (fun i => α i.succ)) = _
      rw [TensorProduct.antipode_def,
        TensorProduct.AlgebraTensorModule.map_tmul,
        LaurentPolynomial.antipode_T, ih]
      congr

theorem torusCharacter_pow (r : ℕ) (α : Fin r → ℤ) (n : ℕ) :
    torusCharacter R r α ^ n = torusCharacter R r (n • α) := by
  induction n with
  | zero =>
      simp only [pow_zero, zero_nsmul]
      induction r with
      | zero => rfl
      | succ r ih =>
          simp only [torusCharacter]
          rw [show (fun i : Fin r => (0 : Fin (r + 1) → ℤ) i.succ) = 0 by rfl,
            ← ih (0 : Fin r → ℤ), Pi.zero_apply, LaurentPolynomial.T_zero]
          exact Algebra.TensorProduct.one_def
  | succ n ih =>
      rw [pow_succ, ih, torusCharacter_mul]
      congr
      exact (succ_nsmul α n).symm

def firstWeight : Fin 2 → ℤ
  | 0 => 1
  | 1 => 0

def secondWeight : Fin 2 → ℤ
  | 0 => 0
  | 1 => 1

noncomputable def diagonalMatrix :
    Matrix (Fin 2) (Fin 2) (splitTorus R 2).Coord :=
  !![torusCharacter R 2 firstWeight, 0;
     0, torusCharacter R 2 secondWeight]

theorem diagonalMatrix_det :
    Matrix.det diagonalMatrix =
      torusCharacter R 2 firstWeight * torusCharacter R 2 secondWeight := by
  rw [Matrix.det_fin_two]
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, diagonalMatrix]

noncomputable def diagonalMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) (splitTorus R 2).Coord :=
  Matrix.GeneralLinearGroup.mk'' diagonalMatrix (by
    rw [diagonalMatrix_det]
    exact (torusCharacter_isUnit 2 firstWeight).mul
      (torusCharacter_isUnit 2 secondWeight))

noncomputable def diagonalPullback :
    GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R]
      (splitTorus R 2).Coord :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) R diagonalMatrixUnit

@[simp]
theorem diagonalPullback_entry (i j : Fin 2) :
    diagonalPullback (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then
        if i = 0 then torusCharacter R 2 firstWeight
        else torusCharacter R 2 secondWeight
      else 0 := by
  rw [diagonalPullback, GeneralLinearCoordinate.pointOfMatrix_entry]
  change diagonalMatrix i j = _
  fin_cases i <;> fin_cases j <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, diagonalMatrix]

theorem diagonalPullback_counit :
    (Bialgebra.counitAlgHom R (splitTorus R 2).Coord).comp diagonalPullback =
      GeneralLinearCoordinate.counitAlgHom (Fin 2) R := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [AlgHom.comp_apply, diagonalPullback_entry,
    GeneralLinearCoordinate.counitAlgHom_entry]
  split_ifs with hij hi
  · exact torusCharacter_counit 2 firstWeight
  · subst j
    have : i = 1 := by fin_cases i <;> simp_all
    subst i
    exact torusCharacter_counit 2 secondWeight
  · rfl

theorem diagonalPullback_comul :
    (Algebra.TensorProduct.map diagonalPullback diagonalPullback).comp
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) R) =
      (Bialgebra.comulAlgHom R (splitTorus R 2).Coord).comp
        diagonalPullback := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [AlgHom.comp_apply,
      GeneralLinearCoordinate.comulAlgHom_entry, Fin.sum_univ_two,
      map_add, Algebra.TensorProduct.map_tmul,
      Bialgebra.comulAlgHom_apply]
  all_goals
    rw [diagonalPullback_entry, diagonalPullback_entry,
      diagonalPullback_entry, diagonalPullback_entry,
      diagonalPullback_entry]
  all_goals norm_num
  all_goals symm
  all_goals apply torusCharacter_comul

noncomputable def diagonalTorus :
    AffineGroupHopf.Hom (splitTorus R 2)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R) :=
  BialgHom.ofAlgHom diagonalPullback diagonalPullback_counit
    diagonalPullback_comul

@[simp]
theorem diagonalTorus_entry (i j : Fin 2) :
    diagonalTorus (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then
        if i = 0 then torusCharacter R 2 firstWeight
        else torusCharacter R 2 secondWeight
      else 0 :=
  diagonalPullback_entry i j

@[simp]
theorem diagonalTorus_toSchemeHom_entry (i j : Fin 2) :
    diagonalTorus.toSchemeHom
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then
        if i = 0 then torusCharacter R 2 firstWeight
        else torusCharacter R 2 secondWeight
      else 0 :=
  diagonalTorus_entry i j

theorem diagonalTorus_antipode_apply
    (x : GeneralLinearCoordinate.Coordinate (Fin 2) R) :
    diagonalTorus (HopfAlgebra.antipode R x) =
      HopfAlgebra.antipode R (diagonalTorus x) := by
  have h := LinearMap.congr_fun
    (bialgHom_comp_antipode (R := R) diagonalTorus) x
  simpa only [LinearMap.comp_apply] using! h

theorem firstAxisCharacter_mem_range (m : ℤ) :
    ∃ x : GeneralLinearCoordinate.Coordinate (Fin 2) R,
      diagonalTorus x = torusCharacter R 2 (m • firstWeight) := by
  cases m with
  | ofNat n =>
      refine ⟨GeneralLinearCoordinate.entry (Fin 2) R 0 0 ^ n, ?_⟩
      rw [map_pow, diagonalTorus_entry]
      norm_num
      exact torusCharacter_pow 2 firstWeight n
  | negSucc n =>
      let x := GeneralLinearCoordinate.entry (Fin 2) R 0 0 ^ (n + 1)
      refine ⟨HopfAlgebra.antipode R x, ?_⟩
      dsimp [x]
      calc
        diagonalTorus (HopfAlgebra.antipode R
            (GeneralLinearCoordinate.entry (Fin 2) R 0 0 ^ (n + 1))) =
            HopfAlgebra.antipode R
              (diagonalTorus
                (GeneralLinearCoordinate.entry (Fin 2) R 0 0 ^ (n + 1))) :=
          diagonalTorus_antipode_apply _
        _ = HopfAlgebra.antipode R
              (torusCharacter R 2 firstWeight ^ (n + 1)) := by
          rw [map_pow, diagonalTorus_entry]
          norm_num
        _ = torusCharacter R 2 (Int.negSucc n • firstWeight) := by
          rw [torusCharacter_pow, torusCharacter_antipode]
          congr
          funext i
          fin_cases i <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, firstWeight] <;> omega

theorem secondAxisCharacter_mem_range (m : ℤ) :
    ∃ x : GeneralLinearCoordinate.Coordinate (Fin 2) R,
      diagonalTorus x = torusCharacter R 2 (m • secondWeight) := by
  cases m with
  | ofNat n =>
      refine ⟨GeneralLinearCoordinate.entry (Fin 2) R 1 1 ^ n, ?_⟩
      rw [map_pow, diagonalTorus_entry]
      norm_num
      exact torusCharacter_pow 2 secondWeight n
  | negSucc n =>
      let x := GeneralLinearCoordinate.entry (Fin 2) R 1 1 ^ (n + 1)
      refine ⟨HopfAlgebra.antipode R x, ?_⟩
      dsimp [x]
      calc
        diagonalTorus (HopfAlgebra.antipode R
            (GeneralLinearCoordinate.entry (Fin 2) R 1 1 ^ (n + 1))) =
            HopfAlgebra.antipode R
              (diagonalTorus
                (GeneralLinearCoordinate.entry (Fin 2) R 1 1 ^ (n + 1))) :=
          diagonalTorus_antipode_apply _
        _ = HopfAlgebra.antipode R
              (torusCharacter R 2 secondWeight ^ (n + 1)) := by
          rw [map_pow, diagonalTorus_entry]
          norm_num
        _ = torusCharacter R 2 (Int.negSucc n • secondWeight) := by
          rw [torusCharacter_pow, torusCharacter_antipode]
          congr
          funext i
          fin_cases i <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, secondWeight] <;> omega

theorem torusCharacter_mem_range (α : Fin 2 → ℤ) :
    ∃ x : GeneralLinearCoordinate.Coordinate (Fin 2) R,
      diagonalTorus x = torusCharacter R 2 α := by
  obtain ⟨x, hx⟩ := firstAxisCharacter_mem_range (R := R) (α 0)
  obtain ⟨y, hy⟩ := secondAxisCharacter_mem_range (R := R) (α 1)
  refine ⟨x * y, ?_⟩
  rw [map_mul, hx, hy, torusCharacter_mul]
  congr
  funext i
  fin_cases i <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, firstWeight, secondWeight]

theorem nested_tmul_scalars (a b c : R)
    (x y : LaurentPolynomial R) :
    (a * b * c) • (x ⊗ₜ[R] (y ⊗ₜ[R] (1 : R))) =
      (a • x) ⊗ₜ[R] ((b • y) ⊗ₜ[R] c) := by
  have hc : y ⊗ₜ[R] c = c • (y ⊗ₜ[R] (1 : R)) := by
    calc
      y ⊗ₜ[R] c = y ⊗ₜ[R] (c • (1 : R)) := by simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]
      _ = (c • y) ⊗ₜ[R] (1 : R) :=
        TensorProduct.tmul_smul c y 1
      _ = c • (y ⊗ₜ[R] (1 : R)) :=
        (TensorProduct.smul_tmul' c y 1).symm
  have hmove (r : R) (u : LaurentPolynomial R)
      (v : LaurentPolynomial R ⊗[R] R) :
      u ⊗ₜ[R] (r • v) = r • (u ⊗ₜ[R] v) := by
    exact (TensorProduct.tmul_smul r u v).trans
      (TensorProduct.smul_tmul' r u v).symm
  calc
    (a * b * c) • (x ⊗ₜ[R] (y ⊗ₜ[R] (1 : R))) =
        a • ((b * c) • (x ⊗ₜ[R] (y ⊗ₜ[R] (1 : R)))) := by
      rw [smul_smul]
      ring
    _ = a • (x ⊗ₜ[R] ((b * c) • (y ⊗ₜ[R] (1 : R)))) := by
      rw [hmove]
    _ = a • (x ⊗ₜ[R] (b • (c • (y ⊗ₜ[R] (1 : R))))) := by
      rw [smul_smul]
    _ = a • (x ⊗ₜ[R] (b • (y ⊗ₜ[R] c))) := by
      rw [hc]
    _ = a • (x ⊗ₜ[R] ((b • y) ⊗ₜ[R] c)) := by
      exact congrArg (fun z => a • (x ⊗ₜ[R] z))
        (TensorProduct.smul_tmul' b y c)
    _ = (a • x) ⊗ₜ[R] ((b • y) ⊗ₜ[R] c) :=
      TensorProduct.smul_tmul' a x _

theorem diagonalTorus_surjective :
    Function.Surjective (diagonalTorus (R := R)) := by
  intro z
  change LaurentPolynomial R ⊗[R]
      (LaurentPolynomial R ⊗[R] R) at z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero diagonalTorus⟩
  | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by rw [map_add, hx', hy']⟩
  | tmul p q =>
      induction p using LaurentPolynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
          obtain ⟨x₁, hx₁⟩ := hp₁
          obtain ⟨x₂, hx₂⟩ := hp₂
          refine ⟨x₁ + x₂, ?_⟩
          rw [map_add, hx₁, hx₂, TensorProduct.add_tmul]
      | C_mul_T m a =>
          induction q using TensorProduct.induction_on with
          | zero => exact ⟨0, by simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]; try exact map_zero _⟩
          | add q₁ q₂ hq₁ hq₂ =>
              obtain ⟨x₁, hx₁⟩ := hq₁
              obtain ⟨x₂, hx₂⟩ := hq₂
              refine ⟨x₁ + x₂, ?_⟩
              rw [map_add, hx₁, hx₂, TensorProduct.tmul_add]
          | tmul p' c =>
              induction p' using LaurentPolynomial.induction_on' with
              | add p₁ p₂ hp₁ hp₂ =>
                  obtain ⟨x₁, hx₁⟩ := hp₁
                  obtain ⟨x₂, hx₂⟩ := hp₂
                  refine ⟨x₁ + x₂, ?_⟩
                  rw [map_add, hx₁, hx₂, TensorProduct.add_tmul,
                    TensorProduct.tmul_add]
              | C_mul_T n b =>
                  let α : Fin 2 → ℤ := fun i => if i = 0 then m else n
                  obtain ⟨x, hx⟩ := torusCharacter_mem_range (R := R) α
                  refine ⟨(a * b * c) • x, ?_⟩
                  rw [map_smul, hx]
                  change (a * b * c) •
                      ((LaurentPolynomial.T m : LaurentPolynomial R) ⊗ₜ[R]
                        ((LaurentPolynomial.T n : LaurentPolynomial R) ⊗ₜ[R]
                          (1 : R))) =
                    (LaurentPolynomial.C a * LaurentPolynomial.T m) ⊗ₜ[R]
                      ((LaurentPolynomial.C b * LaurentPolynomial.T n) ⊗ₜ[R] c)
                  rw [← LaurentPolynomial.smul_eq_C_mul,
                    ← LaurentPolynomial.smul_eq_C_mul]
                  exact nested_tmul_scalars a b c
                    (LaurentPolynomial.T m) (LaurentPolynomial.T n)

noncomputable def upperUnipotentMatrix :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  !![1, Polynomial.X; 0, 1]

noncomputable def lowerUnipotentMatrix :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  !![1, 0; Polynomial.X, 1]

noncomputable def upperUnipotentMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) (Polynomial R) :=
  Matrix.GeneralLinearGroup.mk'' upperUnipotentMatrix (by
    rw [Matrix.det_fin_two]
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperUnipotentMatrix])

noncomputable def lowerUnipotentMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) (Polynomial R) :=
  Matrix.GeneralLinearGroup.mk'' lowerUnipotentMatrix (by
    rw [Matrix.det_fin_two]
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, lowerUnipotentMatrix])

noncomputable def upperPullback :
    GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R] Polynomial R :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) R upperUnipotentMatrixUnit

noncomputable def lowerPullback :
    GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R] Polynomial R :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) R lowerUnipotentMatrixUnit

@[simp]
theorem upperPullback_entry (i j : Fin 2) :
    upperPullback (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then 1 else if i = 0 ∧ j = 1 then Polynomial.X else 0 := by
  rw [upperPullback, GeneralLinearCoordinate.pointOfMatrix_entry]
  change upperUnipotentMatrix i j = _
  fin_cases i <;> fin_cases j <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperUnipotentMatrix]

@[simp]
theorem lowerPullback_entry (i j : Fin 2) :
    lowerPullback (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then 1 else if i = 1 ∧ j = 0 then Polynomial.X else 0 := by
  rw [lowerPullback, GeneralLinearCoordinate.pointOfMatrix_entry]
  change lowerUnipotentMatrix i j = _
  fin_cases i <;> fin_cases j <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, lowerUnipotentMatrix]

theorem upperPullback_counit :
    (AdditiveGroupCoordinate.counitAlgHom R).comp upperPullback =
      GeneralLinearCoordinate.counitAlgHom (Fin 2) R := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, GeneralLinearCoordinate.counitAlgHom_entry]

theorem lowerPullback_counit :
    (AdditiveGroupCoordinate.counitAlgHom R).comp lowerPullback =
      GeneralLinearCoordinate.counitAlgHom (Fin 2) R := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, GeneralLinearCoordinate.counitAlgHom_entry]

theorem upperPullback_comul :
    (Algebra.TensorProduct.map upperPullback upperPullback).comp
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) R) =
      (AdditiveGroupCoordinate.comulAlgHom R).comp upperPullback := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, GeneralLinearCoordinate.comulAlgHom_entry, Fin.sum_univ_two]
  all_goals
    first
    | exact Algebra.TensorProduct.one_def.symm
    | abel

theorem lowerPullback_comul :
    (Algebra.TensorProduct.map lowerPullback lowerPullback).comp
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) R) =
      (AdditiveGroupCoordinate.comulAlgHom R).comp lowerPullback := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, GeneralLinearCoordinate.comulAlgHom_entry, Fin.sum_univ_two]
  all_goals exact Algebra.TensorProduct.one_def.symm

noncomputable def upperRoot :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R) :=
  BialgHom.ofAlgHom upperPullback upperPullback_counit upperPullback_comul

noncomputable def lowerRoot :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R) :=
  BialgHom.ofAlgHom lowerPullback lowerPullback_counit lowerPullback_comul

@[simp]
theorem upperRoot_entry (i j : Fin 2) :
    upperRoot (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then 1 else if i = 0 ∧ j = 1 then Polynomial.X else 0 :=
  upperPullback_entry i j

@[simp]
theorem lowerRoot_entry (i j : Fin 2) :
    lowerRoot (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then 1 else if i = 1 ∧ j = 0 then Polynomial.X else 0 :=
  lowerPullback_entry i j

@[simp]
theorem upperRoot_toSchemeHom_entry (i j : Fin 2) :
    upperRoot.toSchemeHom (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then 1 else if i = 0 ∧ j = 1 then Polynomial.X else 0 :=
  upperRoot_entry i j

@[simp]
theorem lowerRoot_toSchemeHom_entry (i j : Fin 2) :
    lowerRoot.toSchemeHom (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then 1 else if i = 1 ∧ j = 0 then Polynomial.X else 0 :=
  lowerRoot_entry i j

theorem upperRoot_surjective :
    Function.Surjective (upperRoot (R := R)) := by
  intro q
  refine ⟨Polynomial.aeval
    (GeneralLinearCoordinate.entry (Fin 2) R 0 1) q, ?_⟩
  have h := AlgHom.congr_fun
    (Polynomial.aeval_algHom upperPullback
      (GeneralLinearCoordinate.entry (Fin 2) R 0 1)) q
  simpa using! h.symm

theorem lowerRoot_surjective :
    Function.Surjective (lowerRoot (R := R)) := by
  intro q
  refine ⟨Polynomial.aeval
    (GeneralLinearCoordinate.entry (Fin 2) R 1 0) q, ?_⟩
  have h := AlgHom.congr_fun
    (Polynomial.aeval_algHom lowerPullback
      (GeneralLinearCoordinate.entry (Fin 2) R 1 0)) q
  simpa using! h.symm

def upperWeight : Fin 2 → ℤ
  | 0 => 1
  | 1 => -1

def lowerWeight : Fin 2 → ℤ := -upperWeight

theorem inverseDiagonal_entry (i j : Fin 2) :
    AffineGroupHopf.inverseSchemeHom diagonalTorus
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then
        if i = 0 then torusCharacter R 2 (-firstWeight)
        else torusCharacter R 2 (-secondWeight)
      else 0 := by
  change diagonalTorus (HopfAlgebra.antipode R
    (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [diagonalTorus_antipode_apply, diagonalTorus_entry]
  split_ifs with hij hi
  · exact torusCharacter_antipode 2 firstWeight
  · exact torusCharacter_antipode 2 secondWeight
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]; try exact map_zero _

theorem gl2_comul_entry (i j : Fin 2) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).comulAlgHom
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ r, GeneralLinearCoordinate.entry (Fin 2) R i r ⊗ₜ[R]
        GeneralLinearCoordinate.entry (Fin 2) R r j :=
  GeneralLinearCoordinate.comulAlgHom_entry (Fin 2) R i j

theorem multiplyThreeMaps_entry
    (f : GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R]
      (splitTorus R 2).Coord)
    (g : GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R] Polynomial R)
    (h : GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R]
      (splitTorus R 2).Coord)
    (i j : Fin 2) :
    AffineGroupHopf.multiplyThreeMaps
        (G := GeneralLinearCoordinate.affineGroup (Fin 2) R)
        (X := splitTorus R 2)
        (Y := AdditiveGroupCoordinate.affineGroup R)
        (Z := splitTorus R 2) f g h
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ a, f (GeneralLinearCoordinate.entry (Fin 2) R i a) ⊗ₜ[R]
        (∑ b, g (GeneralLinearCoordinate.entry (Fin 2) R a b) ⊗ₜ[R]
          h (GeneralLinearCoordinate.entry (Fin 2) R b j)) := by
  rw [AffineGroupHopf.multiplyThreeMaps,
    AffineGroupHopf.multiplyMaps_apply, gl2_comul_entry]
  simp only [map_sum, Algebra.TensorProduct.map_tmul]
  apply Finset.sum_congr rfl
  intro a _
  rw [AffineGroupHopf.multiplyMaps_apply,
    gl2_comul_entry]
  simp only [map_sum, Algebra.TensorProduct.map_tmul]
  rfl

theorem duplicateTorusFactor_tmul' (s t : (splitTorus R 2).Coord)
    (p : Polynomial R) :
    duplicateTorusFactor R 2 (s ⊗ₜ[R] (p ⊗ₜ[R] t)) =
      (s * t) ⊗ₜ[R] p := by
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, duplicateTorusFactor, Algebra.TensorProduct.tmul_mul_tmul]

theorem torusConjugationMap_entry
    (u : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R))
    (i j : Fin 2) :
    AffineGroupHopf.torusConjugationMap diagonalTorus u
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ a, ∑ b,
        (diagonalTorus (GeneralLinearCoordinate.entry (Fin 2) R i a) *
          AffineGroupHopf.inverseSchemeHom diagonalTorus
            (GeneralLinearCoordinate.entry (Fin 2) R b j)) ⊗ₜ[R]
          u (GeneralLinearCoordinate.entry (Fin 2) R a b) := by
  let E := GeneralLinearCoordinate.entry (Fin 2) R
  calc
    AffineGroupHopf.torusConjugationMap diagonalTorus u (E i j) =
        duplicateTorusFactor R 2
          (AffineGroupHopf.multiplyThreeMaps diagonalTorus.toSchemeHom
            u.toSchemeHom (AffineGroupHopf.inverseSchemeHom diagonalTorus)
              (E i j)) := rfl
    _ = duplicateTorusFactor R 2
        (∑ a, diagonalTorus (E i a) ⊗ₜ[R]
          (∑ b, u (E a b) ⊗ₜ[R]
            AffineGroupHopf.inverseSchemeHom diagonalTorus (E b j))) :=
      congrArg (duplicateTorusFactor R 2)
        (multiplyThreeMaps_entry diagonalTorus.toSchemeHom u.toSchemeHom
          (AffineGroupHopf.inverseSchemeHom diagonalTorus) i j)
    _ = ∑ a, ∑ b,
        (diagonalTorus (E i a) *
          AffineGroupHopf.inverseSchemeHom diagonalTorus (E b j)) ⊗ₜ[R]
          u (E a b) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [TensorProduct.tmul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro b _
      exact duplicateTorusFactor_tmul' _ _ _

@[simp]
theorem torusCharacter_mul_neg (α : Fin 2 → ℤ) :
    torusCharacter R 2 α * torusCharacter R 2 (-α) = 1 := by
  rw [mul_comm]
  exact torusCharacter_neg_mul 2 α

@[simp]
theorem firstWeight_mul_neg_secondWeight :
    torusCharacter R 2 firstWeight * torusCharacter R 2 (-secondWeight) =
      torusCharacter R 2 upperWeight := by
  rw [torusCharacter_mul]
  congr
  funext i
  fin_cases i <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, firstWeight, secondWeight, upperWeight]

@[simp]
theorem secondWeight_mul_neg_firstWeight :
    torusCharacter R 2 secondWeight * torusCharacter R 2 (-firstWeight) =
      torusCharacter R 2 lowerWeight := by
  rw [torusCharacter_mul]
  congr
  funext i
  fin_cases i <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, firstWeight, secondWeight, lowerWeight, upperWeight]

theorem upperRootWeightMap_entry (i j : Fin 2) :
    AffineGroupHopf.rootWeightMap upperWeight upperRoot
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then 1
      else if i = 0 ∧ j = 1 then
        torusCharacter R 2 upperWeight ⊗ₜ[R] Polynomial.X
      else 0 := by
  change (Polynomial.aeval
    (torusCharacter R 2 upperWeight ⊗ₜ[R] Polynomial.X))
      (upperPullback (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [upperPullback_entry]
  fin_cases i <;> fin_cases j <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord] <;> first | exact map_one _ | exact map_zero _

theorem lowerRootWeightMap_entry (i j : Fin 2) :
    AffineGroupHopf.rootWeightMap lowerWeight lowerRoot
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then 1
      else if i = 1 ∧ j = 0 then
        torusCharacter R 2 lowerWeight ⊗ₜ[R] Polynomial.X
      else 0 := by
  change (Polynomial.aeval
    (torusCharacter R 2 lowerWeight ⊗ₜ[R] Polynomial.X))
      (lowerPullback (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [lowerPullback_entry]
  fin_cases i <;> fin_cases j <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord] <;> first | exact map_one _ | exact map_zero _

theorem upperRoot_weight :
    AffineGroupHopf.torusConjugationMap (diagonalTorus (R := R))
        (upperRoot (R := R)) =
      AffineGroupHopf.rootWeightMap upperWeight (upperRoot (R := R)) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  calc
    AffineGroupHopf.torusConjugationMap diagonalTorus upperRoot
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ a, ∑ b,
        (diagonalTorus (GeneralLinearCoordinate.entry (Fin 2) R i a) *
          AffineGroupHopf.inverseSchemeHom diagonalTorus
            (GeneralLinearCoordinate.entry (Fin 2) R b j)) ⊗ₜ[R]
          upperRoot (GeneralLinearCoordinate.entry (Fin 2) R a b) :=
      torusConjugationMap_entry upperRoot i j
    _ = AffineGroupHopf.rootWeightMap upperWeight upperRoot
        (GeneralLinearCoordinate.entry (Fin 2) R i j) := by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.sum_univ_two]
      all_goals
        simp only [diagonalTorus_entry, inverseDiagonal_entry,
          upperRoot_entry]
      all_goals norm_num
      all_goals
        rw [upperRootWeightMap_entry]
      all_goals norm_num
      all_goals exact Algebra.TensorProduct.one_def.symm

theorem lowerRoot_weight :
    AffineGroupHopf.torusConjugationMap (diagonalTorus (R := R))
        (lowerRoot (R := R)) =
      AffineGroupHopf.rootWeightMap lowerWeight (lowerRoot (R := R)) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  calc
    AffineGroupHopf.torusConjugationMap diagonalTorus lowerRoot
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ a, ∑ b,
        (diagonalTorus (GeneralLinearCoordinate.entry (Fin 2) R i a) *
          AffineGroupHopf.inverseSchemeHom diagonalTorus
            (GeneralLinearCoordinate.entry (Fin 2) R b j)) ⊗ₜ[R]
          lowerRoot (GeneralLinearCoordinate.entry (Fin 2) R a b) :=
      torusConjugationMap_entry lowerRoot i j
    _ = AffineGroupHopf.rootWeightMap lowerWeight lowerRoot
        (GeneralLinearCoordinate.entry (Fin 2) R i j) := by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.sum_univ_two]
      all_goals
        simp only [diagonalTorus_entry, inverseDiagonal_entry,
          lowerRoot_entry]
      all_goals norm_num
      all_goals
        rw [lowerRootWeightMap_entry]
      all_goals norm_num
      all_goals exact Algebra.TensorProduct.one_def.symm

/-! ### Schematic density of the lower--torus--upper big cell -/

abbrev MatrixPolynomialQ (R : Type u) [CommRing R] :=
  GeneralLinearCoordinate.MatrixPolynomial (Fin 2) R

abbrev MatrixFractionQ (R : Type u) [CommRing R] [IsDomain R] :=
  FractionRing (MatrixPolynomialQ R)

-- Mathlib v4.34: instance search for this no longer finishes, so give it directly.
instance matrixFractionQ_faithfulSMul : FaithfulSMul (MatrixPolynomialQ R) (MatrixFractionQ R) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsFractionRing.injective (MatrixPolynomialQ R) (MatrixFractionQ R))

noncomputable def matrixVariable (i j : Fin 2) : MatrixFractionQ R :=
  algebraMap (MatrixPolynomialQ R) (MatrixFractionQ R) (MvPolynomial.X (i, j))

theorem universalDeterminant_ne_zero :
    GeneralLinearCoordinate.universalDeterminant (Fin 2) R ≠ 0 := by
  intro h
  have heval := congrArg
    (GeneralLinearCoordinate.polynomialEval (Fin 2) R
      (1 : Matrix.GeneralLinearGroup (Fin 2) R)) h
  simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, GeneralLinearCoordinate.polynomialEval_universalDeterminant] using! heval

noncomputable def determinantFraction : MatrixFractionQ R :=
  algebraMap (MatrixPolynomialQ R) (MatrixFractionQ R)
    (GeneralLinearCoordinate.universalDeterminant (Fin 2) R)

-- Mathlib v4.34: `simp` now looks for `FaithfulSMul` here; argue through injectivity directly.
theorem determinantFraction_ne_zero :
    determinantFraction (R := R) ≠ (0 : MatrixFractionQ R) := by
  intro h
  apply universalDeterminant_ne_zero (R := R)
  apply IsFractionRing.injective (MatrixPolynomialQ R) (MatrixFractionQ R)
  rw [map_zero]
  exact h

theorem matrixVariable_zero_zero_ne_zero :
    matrixVariable (R := R) 0 0 ≠ (0 : MatrixFractionQ R) := by
  intro h
  apply MvPolynomial.X_ne_zero (R := R) ((0 : Fin 2), (0 : Fin 2))
  apply IsFractionRing.injective (MatrixPolynomialQ R) (MatrixFractionQ R)
  rw [map_zero]
  exact h

noncomputable def firstDiagonalUnit : (MatrixFractionQ R)ˣ :=
  Units.mk0 (matrixVariable 0 0) matrixVariable_zero_zero_ne_zero

noncomputable def secondDiagonalUnit : (MatrixFractionQ R)ˣ :=
  Units.mk0 (determinantFraction / matrixVariable 0 0)
    (div_ne_zero determinantFraction_ne_zero matrixVariable_zero_zero_ne_zero)

noncomputable def laurentEval (x : (MatrixFractionQ R)ˣ) :
    LaurentPolynomial R →ₐ[R] MatrixFractionQ R where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap R (MatrixFractionQ R)) x
  commutes' r := LaurentPolynomial.eval₂_C (algebraMap R (MatrixFractionQ R)) x r

noncomputable def polynomialEval (x : MatrixFractionQ R) :
    Polynomial R →ₐ[R] MatrixFractionQ R := Polynomial.aeval x

noncomputable def secondTorusEval :
    (splitTorus R 1).Coord →ₐ[R] MatrixFractionQ R :=
  Algebra.TensorProduct.lift (laurentEval secondDiagonalUnit)
    (Algebra.ofId R (MatrixFractionQ R)) (fun _ _ => Commute.all _ _)

noncomputable def torusEval :
    (splitTorus R 2).Coord →ₐ[R] MatrixFractionQ R :=
  Algebra.TensorProduct.lift (laurentEval firstDiagonalUnit)
    secondTorusEval (fun _ _ => Commute.all _ _)

noncomputable def lowerParameterEval : Polynomial R →ₐ[R] MatrixFractionQ R :=
  polynomialEval (matrixVariable 1 0 / matrixVariable 0 0)

noncomputable def upperParameterEval : Polynomial R →ₐ[R] MatrixFractionQ R :=
  polynomialEval (matrixVariable 0 1 / matrixVariable 0 0)

noncomputable def torusUpperEval :
    (splitTorus R 2).Coord ⊗[R] Polynomial R →ₐ[R] MatrixFractionQ R :=
  Algebra.TensorProduct.lift torusEval upperParameterEval
    (fun _ _ => Commute.all _ _)

noncomputable def bigCellEval :
    Polynomial R ⊗[R] ((splitTorus R 2).Coord ⊗[R] Polynomial R) →ₐ[R]
      MatrixFractionQ R :=
  Algebra.TensorProduct.lift lowerParameterEval torusUpperEval
    (fun _ _ => Commute.all _ _)

noncomputable def coordinateToFraction :
    GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R] MatrixFractionQ R :=
  IsLocalization.liftAlgHom
    (M := Submonoid.powers
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) R))
    (f := IsScalarTower.toAlgHom R (MatrixPolynomialQ R) (MatrixFractionQ R))
    (fun y => by
      rcases y with ⟨_, n, rfl⟩
      have h := (isUnit_iff_ne_zero.mpr (determinantFraction_ne_zero (R := R))).pow n
      rw [determinantFraction, ← map_pow] at h
      exact h)

@[simp]
theorem coordinateToFraction_algebraMap (p : MatrixPolynomialQ R) :
    coordinateToFraction
        (algebraMap (MatrixPolynomialQ R)
          (GeneralLinearCoordinate.Coordinate (Fin 2) R) p) =
      algebraMap (MatrixPolynomialQ R) (MatrixFractionQ R) p := by
  exact IsLocalization.lift_eq _ p

@[simp]
theorem coordinateToFraction_entry (i j : Fin 2) :
    coordinateToFraction (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      matrixVariable i j := by
  exact coordinateToFraction_algebraMap _

theorem coordinateToFraction_injective :
    Function.Injective (coordinateToFraction (R := R)) := by
  apply IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) R))
    (GeneralLinearCoordinate.Coordinate (Fin 2) R)
    coordinateToFraction.toRingHom
  intro p hp
  change coordinateToFraction
    (algebraMap (MatrixPolynomialQ R)
      (GeneralLinearCoordinate.Coordinate (Fin 2) R) p) = 0 at hp
  rw [coordinateToFraction_algebraMap] at hp
  have hp0 : p = 0 :=
    (IsFractionRing.injective (MatrixPolynomialQ R) (MatrixFractionQ R))
      (by simpa using! hp)
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, hp0]

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
theorem determinantFraction_eq :
    determinantFraction (R := R) =
      matrixVariable (R := R) 0 0 * matrixVariable (R := R) 1 1 -
        matrixVariable (R := R) 0 1 * matrixVariable (R := R) 1 0 := by
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, determinantFraction, GeneralLinearCoordinate.universalDeterminant,
    GeneralLinearCoordinate.universalMatrix, Matrix.det_fin_two, matrixVariable,
    Matrix.mvPolynomialX]

noncomputable def bigCellPullback :
    GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R]
      Polynomial R ⊗[R] ((splitTorus R 2).Coord ⊗[R] Polynomial R) :=
  AffineGroupHopf.multiplyThreeMaps lowerRoot.toSchemeHom
    diagonalPullback upperRoot.toSchemeHom

theorem lowerTorusUpperMaps_entry (i j : Fin 2) :
    AffineGroupHopf.multiplyThreeMaps lowerRoot.toSchemeHom
        diagonalPullback upperRoot.toSchemeHom
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ a, lowerRoot (GeneralLinearCoordinate.entry (Fin 2) R i a) ⊗ₜ[R]
        (∑ b, diagonalPullback (GeneralLinearCoordinate.entry (Fin 2) R a b) ⊗ₜ[R]
          upperRoot (GeneralLinearCoordinate.entry (Fin 2) R b j)) := by
  rw [AffineGroupHopf.multiplyThreeMaps,
    AffineGroupHopf.multiplyMaps_apply, gl2_comul_entry]
  simp only [map_sum, Algebra.TensorProduct.map_tmul]
  apply Finset.sum_congr rfl
  intro a _
  rw [AffineGroupHopf.multiplyMaps_apply, gl2_comul_entry]
  simp only [map_sum, Algebra.TensorProduct.map_tmul]
  rfl

theorem bigCellPullback_entry (i j : Fin 2) :
    bigCellPullback (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ a, lowerRoot (GeneralLinearCoordinate.entry (Fin 2) R i a) ⊗ₜ[R]
        (∑ b, diagonalPullback (GeneralLinearCoordinate.entry (Fin 2) R a b) ⊗ₜ[R]
          upperRoot (GeneralLinearCoordinate.entry (Fin 2) R b j)) :=
  lowerTorusUpperMaps_entry i j

theorem diagonalTorus_entry_zero_zero :
    diagonalTorus (GeneralLinearCoordinate.entry (Fin 2) R 0 0) =
      torusCharacter R 2 firstWeight := by
  simpa using! diagonalTorus_entry 0 0

theorem diagonalTorus_entry_zero_one :
    diagonalTorus (GeneralLinearCoordinate.entry (Fin 2) R 0 1) = 0 := by
  simpa using! diagonalTorus_entry 0 1

theorem diagonalTorus_entry_one_zero :
    diagonalTorus (GeneralLinearCoordinate.entry (Fin 2) R 1 0) = 0 := by
  simpa using! diagonalTorus_entry 1 0

theorem diagonalTorus_entry_one_one :
    diagonalTorus (GeneralLinearCoordinate.entry (Fin 2) R 1 1) =
      torusCharacter R 2 secondWeight := by
  simpa using! diagonalTorus_entry 1 1

theorem diagonalTorusScheme_entry_zero_zero :
    diagonalTorus.toSchemeHom (GeneralLinearCoordinate.entry (Fin 2) R 0 0) =
      torusCharacter R 2 firstWeight :=
  diagonalTorus_entry_zero_zero

theorem diagonalTorusScheme_entry_zero_one :
    diagonalTorus.toSchemeHom (GeneralLinearCoordinate.entry (Fin 2) R 0 1) = 0 :=
  diagonalTorus_entry_zero_one

theorem diagonalTorusScheme_entry_one_zero :
    diagonalTorus.toSchemeHom (GeneralLinearCoordinate.entry (Fin 2) R 1 0) = 0 :=
  diagonalTorus_entry_one_zero

theorem diagonalTorusScheme_entry_one_one :
    diagonalTorus.toSchemeHom (GeneralLinearCoordinate.entry (Fin 2) R 1 1) =
      torusCharacter R 2 secondWeight :=
  diagonalTorus_entry_one_one

theorem bigCellPullback_entry_zero_zero :
    bigCellPullback (GeneralLinearCoordinate.entry (Fin 2) R 0 0) =
      (1 : Polynomial R) ⊗ₜ[R]
        (torusCharacter R 2 firstWeight ⊗ₜ[R] (1 : Polynomial R)) := by
  rw [bigCellPullback_entry]
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, Fin.sum_univ_two, diagonalPullback,
    GeneralLinearCoordinate.pointOfMatrix_entry, diagonalMatrixUnit, diagonalMatrix]

theorem bigCellPullback_entry_zero_one :
    bigCellPullback (GeneralLinearCoordinate.entry (Fin 2) R 0 1) =
      (1 : Polynomial R) ⊗ₜ[R]
        (torusCharacter R 2 firstWeight ⊗ₜ[R] Polynomial.X) := by
  rw [bigCellPullback_entry]
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, Fin.sum_univ_two, diagonalPullback,
    GeneralLinearCoordinate.pointOfMatrix_entry, diagonalMatrixUnit, diagonalMatrix]

theorem bigCellPullback_entry_one_zero :
    bigCellPullback (GeneralLinearCoordinate.entry (Fin 2) R 1 0) =
      Polynomial.X ⊗ₜ[R]
        (torusCharacter R 2 firstWeight ⊗ₜ[R] (1 : Polynomial R)) := by
  rw [bigCellPullback_entry]
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, Fin.sum_univ_two, diagonalPullback,
    GeneralLinearCoordinate.pointOfMatrix_entry, diagonalMatrixUnit, diagonalMatrix]

theorem bigCellPullback_entry_one_one :
    bigCellPullback (GeneralLinearCoordinate.entry (Fin 2) R 1 1) =
      Polynomial.X ⊗ₜ[R]
          (torusCharacter R 2 firstWeight ⊗ₜ[R] Polynomial.X) +
        (1 : Polynomial R) ⊗ₜ[R]
          (torusCharacter R 2 secondWeight ⊗ₜ[R] (1 : Polynomial R)) := by
  rw [bigCellPullback_entry]
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, Fin.sum_univ_two, diagonalPullback,
    GeneralLinearCoordinate.pointOfMatrix_entry, diagonalMatrixUnit, diagonalMatrix]

@[simp]
theorem lowerParameterEval_X :
    lowerParameterEval (R := R) Polynomial.X =
      matrixVariable (R := R) 1 0 / matrixVariable (R := R) 0 0 := by
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, lowerParameterEval, polynomialEval]

@[simp]
theorem upperParameterEval_X :
    upperParameterEval (R := R) Polynomial.X =
      matrixVariable (R := R) 0 1 / matrixVariable (R := R) 0 0 := by
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperParameterEval, polynomialEval]

@[simp]
theorem torusEval_firstWeight :
    torusEval (torusCharacter R 2 firstWeight) = matrixVariable 0 0 := by
  simp [torusEval, secondTorusEval, laurentEval, torusCharacter,
    firstWeight, firstDiagonalUnit]

@[simp]
theorem torusEval_secondWeight :
    torusEval (torusCharacter R 2 secondWeight) =
      determinantFraction / matrixVariable 0 0 := by
  simp [torusEval, secondTorusEval, laurentEval, torusCharacter,
    secondWeight, secondDiagonalUnit]

theorem bigCellEval_tmul (p : Polynomial R) (t : (splitTorus R 2).Coord)
    (q : Polynomial R) :
    bigCellEval (R := R) (p ⊗ₜ[R] (t ⊗ₜ[R] q)) =
      lowerParameterEval (R := R) p *
        (torusEval (R := R) t * upperParameterEval (R := R) q) := by
  rw [bigCellEval, Algebra.TensorProduct.lift_tmul,
    torusUpperEval, Algebra.TensorProduct.lift_tmul]

theorem bigCellEval_comp :
    (bigCellEval (R := R)).comp (bigCellPullback (R := R)) =
      coordinateToFraction (R := R) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j
  · change bigCellEval (R := R) (bigCellPullback (R := R)
      (GeneralLinearCoordinate.entry (Fin 2) R 0 0)) = _
    rw [bigCellPullback_entry_zero_zero]
    rw [bigCellEval_tmul]
    simpa using! torusEval_firstWeight
  · change bigCellEval (R := R) (bigCellPullback (R := R)
      (GeneralLinearCoordinate.entry (Fin 2) R 0 1)) = _
    rw [bigCellPullback_entry_zero_one]
    rw [bigCellEval_tmul]
    simp only [map_one, one_mul, upperParameterEval_X,
      coordinateToFraction_entry]
    calc
      torusEval (torusCharacter R 2 firstWeight) *
          (matrixVariable 0 1 / matrixVariable 0 0) =
          matrixVariable 0 0 *
            (matrixVariable 0 1 / matrixVariable 0 0) :=
        congrArg (fun z => z * (matrixVariable 0 1 / matrixVariable 0 0))
          torusEval_firstWeight
      _ = matrixVariable 0 1 := by
        field_simp [matrixVariable_zero_zero_ne_zero]
  · change bigCellEval (R := R) (bigCellPullback (R := R)
      (GeneralLinearCoordinate.entry (Fin 2) R 1 0)) = _
    rw [bigCellPullback_entry_one_zero]
    rw [bigCellEval_tmul]
    simp only [lowerParameterEval_X, map_one, mul_one,
      coordinateToFraction_entry]
    calc
      matrixVariable 1 0 / matrixVariable 0 0 *
          torusEval (torusCharacter R 2 firstWeight) =
          matrixVariable 1 0 / matrixVariable 0 0 * matrixVariable 0 0 :=
        congrArg (fun z => matrixVariable 1 0 / matrixVariable 0 0 * z)
          torusEval_firstWeight
      _ = matrixVariable 1 0 := by
        field_simp [matrixVariable_zero_zero_ne_zero]
  · change bigCellEval (R := R) (bigCellPullback (R := R)
      (GeneralLinearCoordinate.entry (Fin 2) R 1 1)) = _
    rw [bigCellPullback_entry_one_one]
    change bigCellEval (R := R)
        (Polynomial.X ⊗ₜ[R]
          (torusCharacter R 2 firstWeight ⊗ₜ[R] Polynomial.X)) +
        bigCellEval (R := R)
          ((1 : Polynomial R) ⊗ₜ[R]
            (torusCharacter R 2 secondWeight ⊗ₜ[R]
              (1 : Polynomial R))) = _
    rw [bigCellEval_tmul, bigCellEval_tmul]
    simp only [lowerParameterEval_X, upperParameterEval_X, map_one,
      one_mul, mul_one, coordinateToFraction_entry]
    calc
      matrixVariable 1 0 / matrixVariable 0 0 *
            (torusEval (torusCharacter R 2 firstWeight) *
              (matrixVariable 0 1 / matrixVariable 0 0)) +
          torusEval (torusCharacter R 2 secondWeight) =
        matrixVariable 1 0 / matrixVariable 0 0 *
            (matrixVariable 0 0 *
              (matrixVariable 0 1 / matrixVariable 0 0)) +
          determinantFraction / matrixVariable 0 0 := by
            congr 1
            · exact congrArg
                (fun z => matrixVariable 1 0 / matrixVariable 0 0 *
                  (z * (matrixVariable 0 1 / matrixVariable 0 0)))
                torusEval_firstWeight
            · exact torusEval_secondWeight
      _ = matrixVariable 1 1 := by
        rw [determinantFraction_eq]
        field_simp [matrixVariable_zero_zero_ne_zero]
        ring

theorem bigCellPullback_injective :
    Function.Injective (bigCellPullback (R := R)) := by
  intro x y hxy
  apply coordinateToFraction_injective (R := R)
  rw [← bigCellEval_comp (R := R)]
  exact congrArg (bigCellEval (R := R)) hxy

theorem tensorMap_eq_zero_of_mem_idealTensorSum
    {X Y : Type*} [CommRing X] [Algebra R X]
    [CommRing Y] [Algebra R Y]
    {I : Ideal (GeneralLinearCoordinate.Coordinate (Fin 2) R)}
    (f : GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R] X)
    (g : GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R] Y)
    (hf : ∀ a ∈ I, f a = 0) (hg : ∀ a ∈ I, g a = 0)
    {x : GeneralLinearCoordinate.Coordinate (Fin 2) R ⊗[R]
      GeneralLinearCoordinate.Coordinate (Fin 2) R}
    (hx : x ∈ idealTensorSum R I) :
    TensorProduct.map f.toLinearMap g.toLinearMap x = 0 := by
  have hsubf : f.toLinearMap ∘ₗ ((I.restrictScalars R).subtype) = 0 := by
    ext a
    exact hf a.1 a.2
  have hsubg : g.toLinearMap ∘ₗ ((I.restrictScalars R).subtype) = 0 := by
    ext a
    exact hg a.1 a.2
  have hle : idealTensorSum R I ≤ LinearMap.ker
      (TensorProduct.map f.toLinearMap g.toLinearMap) := by
    refine sup_le (LinearMap.range_le_ker_iff.mpr ?_)
      (LinearMap.range_le_ker_iff.mpr ?_)
    · rw [← TensorProduct.map_comp, hsubf, LinearMap.comp_id,
        TensorProduct.map_zero_left]
    · rw [← TensorProduct.map_comp, hsubg, LinearMap.comp_id,
        TensorProduct.map_zero_right]
  exact hle hx

theorem multiplyMaps_annihilates
    {X Y : AffineGroupHopf R}
    (H : (GeneralLinearCoordinate.affineGroup (Fin 2) R).ClosedSubgroup)
    (f : AffineGroupHopf.SchemeHom X
      (GeneralLinearCoordinate.affineGroup (Fin 2) R))
    (g : AffineGroupHopf.SchemeHom Y
      (GeneralLinearCoordinate.affineGroup (Fin 2) R))
    (hf : ∀ a ∈ H.ideal.toIdeal, f a = 0)
    (hg : ∀ a ∈ H.ideal.toIdeal, g a = 0) :
    ∀ a ∈ H.ideal.toIdeal, AffineGroupHopf.multiplyMaps f g a = 0 := by
  intro a ha
  exact tensorMap_eq_zero_of_mem_idealTensorSum f g hf hg
    (H.ideal.comul_mem a ha)

theorem bigCellPullback_annihilates
    (H : (GeneralLinearCoordinate.affineGroup (Fin 2) R).ClosedSubgroup)
    (hLower : ∀ a ∈ H.ideal.toIdeal, lowerRoot a = 0)
    (hTorus : ∀ a ∈ H.ideal.toIdeal, diagonalTorus a = 0)
    (hUpper : ∀ a ∈ H.ideal.toIdeal, upperRoot a = 0) :
    ∀ a ∈ H.ideal.toIdeal, bigCellPullback a = 0 := by
  have hDiagonal : ∀ a ∈ H.ideal.toIdeal, diagonalPullback a = 0 := by
    intro a ha
    exact hTorus a ha
  exact multiplyMaps_annihilates H lowerRoot.toSchemeHom
    (AffineGroupHopf.multiplyMaps diagonalPullback upperRoot.toSchemeHom)
    hLower (multiplyMaps_annihilates H diagonalPullback upperRoot.toSchemeHom
      hDiagonal hUpper)

theorem generated_by_diagonal_and_roots
    (H : (GeneralLinearCoordinate.affineGroup (Fin 2) R).ClosedSubgroup)
    (hTorus : ∀ a ∈ H.ideal.toIdeal, diagonalTorus a = 0)
    (hUpper : ∀ a ∈ H.ideal.toIdeal, upperRoot a = 0)
    (hLower : ∀ a ∈ H.ideal.toIdeal, lowerRoot a = 0) :
    H.ideal.toIdeal = ⊥ := by
  apply bot_unique
  intro a ha
  have hBig := bigCellPullback_annihilates H hLower hTorus hUpper a ha
  have ha0 : a = 0 := by
    apply bigCellPullback_injective
    exact hBig.trans (bigCellPullback (R := R)).map_zero.symm
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, ha0]

/-! ### The complete split reductive datum -/

noncomputable def roots : Finset (Fin 2 → ℤ) :=
  {upperWeight, lowerWeight}

theorem mem_roots_iff (alpha : Fin 2 → ℤ) :
    alpha ∈ roots ↔ alpha = upperWeight ∨ alpha = lowerWeight := by
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, roots]

theorem upperWeight_ne_zero : upperWeight ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [upperWeight] at h0

theorem lowerWeight_ne_zero : lowerWeight ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [lowerWeight, upperWeight] at h0

theorem lowerWeight_ne_upperWeight : lowerWeight ≠ upperWeight := by
  intro h
  have h0 := congrFun h 0
  norm_num [lowerWeight, upperWeight] at h0

theorem roots_ne_zero (alpha : Fin 2 → ℤ) (halpha : alpha ∈ roots) :
    alpha ≠ 0 := by
  rcases (mem_roots_iff alpha).mp halpha with rfl | rfl
  · exact upperWeight_ne_zero
  · exact lowerWeight_ne_zero

theorem roots_neg (alpha : Fin 2 → ℤ) (halpha : alpha ∈ roots) :
    -alpha ∈ roots := by
  rw [mem_roots_iff] at halpha ⊢
  rcases halpha with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, lowerWeight])

noncomputable def rootEmbedding (alpha : Fin 2 → ℤ) (_ : alpha ∈ roots) :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup (Fin 2) R) :=
  if alpha = upperWeight then upperRoot else lowerRoot

theorem rootEmbedding_surjective (alpha : Fin 2 → ℤ) (halpha : alpha ∈ roots) :
    Function.Surjective (rootEmbedding (R := R) alpha halpha) := by
  by_cases h : alpha = upperWeight
  · simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding, h] using! upperRoot_surjective
  · have halower : alpha = lowerWeight :=
      ((mem_roots_iff alpha).mp halpha).resolve_left h
    simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding, h, halower] using! lowerRoot_surjective

theorem rootEmbedding_weight (alpha : Fin 2 → ℤ) (halpha : alpha ∈ roots) :
    AffineGroupHopf.torusConjugationMap (diagonalTorus (R := R))
        (rootEmbedding (R := R) alpha halpha) =
      AffineGroupHopf.rootWeightMap alpha
        (rootEmbedding (R := R) alpha halpha) := by
  by_cases h : alpha = upperWeight
  · subst alpha
    simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding] using! upperRoot_weight
  · have halower : alpha = lowerWeight :=
      ((mem_roots_iff alpha).mp halpha).resolve_left h
    subst alpha
    simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding, lowerWeight_ne_upperWeight] using! lowerRoot_weight

noncomputable def splitReductiveDatum :
    AffineGroupHopf.SplitReductiveDatum
      (GeneralLinearCoordinate.affineGroup (Fin 2) R) where
  flat := StandardModularModelIdentification.generalLinearTwo_flat R
  rank := 2
  torusEmb := diagonalTorus
  torusEmb_surjective := diagonalTorus_surjective
  roots := roots
  roots_ne_zero := roots_ne_zero
  roots_neg := roots_neg
  rootEmb := rootEmbedding
  rootEmb_surjective := rootEmbedding_surjective
  root_weight := rootEmbedding_weight
  generated := by
    intro H hTorus hRoots
    apply generated_by_diagonal_and_roots H hTorus
    · intro a ha
      have h := hRoots upperWeight (by simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, roots]) a ha
      simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding] using! h
    · intro a ha
      have h := hRoots lowerWeight (by simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, roots]) a ha
      simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding, lowerWeight_ne_upperWeight] using! h

/-- `GL₂` is weakly (root-generation) reductive (`IsReductive`): it carries a
weighted root-generation datum.  This is not SGA 3 reductivity. -/
theorem isReductive :
    AffineGroupHopf.IsReductive
      (GeneralLinearCoordinate.affineGroup (Fin 2) R) :=
  ⟨splitReductiveDatum⟩

end GL2SplitReductive

end VasiuICM
