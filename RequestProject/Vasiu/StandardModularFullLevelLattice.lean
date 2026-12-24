import RequestProject.Vasiu.StandardModularFullLevelReduction
import Mathlib.Algebra.Module.Lattice

-- Mathlib Dec 2026: the old `Submodule.IsLattice` (finitely generated and spanning) is now
-- `Submodule.IsFullLattice`; the statements below use it to keep their meaning.
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace VasiuICM.StandardModularFullLevelReduction

open IsDedekindDomain
open scoped BigOperators RestrictedProduct

abbrev RationalVector := Fin 2 → ℚ
abbrev FiniteAdeleVector := Fin 2 → RationalFiniteAdeleRing

theorem intCast_mem_integralSet (z : ℤ) :
    (z : RationalFiniteAdeleRing) ∈
      rationalFiniteAdeleIntegralSet := by
  rw [show (z : RationalFiniteAdeleRing) =
    algebraMap ℚ RationalFiniteAdeleRing (z : ℚ) by
      calc
        (z : RationalFiniteAdeleRing) =
            algebraMap ℤ RationalFiniteAdeleRing z :=
          (map_intCast (algebraMap ℤ RationalFiniteAdeleRing) z).symm
        _ = algebraMap ℚ RationalFiniteAdeleRing
            (algebraMap ℤ ℚ z) :=
          (IsScalarTower.algebraMap_apply ℤ ℚ RationalFiniteAdeleRing z).symm
        _ = algebraMap ℚ RationalFiniteAdeleRing (z : ℚ) := by rfl]
  apply (rational_mem_finiteAdeleIntegralSet_iff_isInt (z : ℚ)).mpr
  rw [Rat.isInt, Nat.beq_eq_true_eq, Rat.den_intCast]

noncomputable def integralAdeleVectorSubmodule :
    Submodule ℤ FiniteAdeleVector where
  carrier := {x | ∀ i, x i ∈ rationalFiniteAdeleIntegralSet}
  zero_mem' := by
    intro i
    exact RationalFiniteAdeleIntegralSet.zero_mem
  add_mem' := by
    intro x y hx hy i
    exact RationalFiniteAdeleIntegralSet.add_mem (hx i) (hy i)
  smul_mem' := by
    intro z x hx i
    simp only [Pi.smul_apply]
    rw [zsmul_eq_mul]
    simpa only [map_intCast] using! RationalFiniteAdeleIntegralSet.mul_mem
      (intCast_mem_integralSet z) (hx i)

noncomputable def rationalIntegerVectorSubmodule :
    Submodule ℤ RationalVector where
  carrier := {x | ∀ i, ∃ z : ℤ, (z : ℚ) = x i}
  zero_mem' := by
    intro i
    exact ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]⟩
  smul_mem' := by
    intro z x hx i
    obtain ⟨a, ha⟩ := hx i
    exact ⟨z * a, by simp [ha]⟩

noncomputable def integerBasisVector (i : Fin 2) : RationalVector :=
  Pi.single i 1

theorem integerBasisVector_mem (i : Fin 2) :
    integerBasisVector i ∈ rationalIntegerVectorSubmodule := by
  intro j
  fin_cases i <;> fin_cases j <;> simp [integerBasisVector]

theorem rationalIntegerVectorSubmodule_eq_span :
    rationalIntegerVectorSubmodule =
      Submodule.span ℤ (Set.range integerBasisVector) := by
  apply le_antisymm
  · intro x hx
    have hcoord : ∀ i, ∃ z : ℤ, (z : ℚ) = x i := hx
    choose z hz using hcoord
    have hsum : x = ∑ i, (z i : ℚ) • integerBasisVector i := by
      ext i
      fin_cases i <;> simp [integerBasisVector, hz]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact integerBasisVector_mem i

instance rationalIntegerVectorSubmodule_isLattice :
    Submodule.IsFullLattice ℚ rationalIntegerVectorSubmodule where
  fg := by
    rw [rationalIntegerVectorSubmodule_eq_span]
    exact Submodule.fg_span (Set.finite_range integerBasisVector)
  linearIndepOn _ _ := (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  span_eq_top := by
    apply top_unique
    intro x hx
    have hsum : x = ∑ i, x i • integerBasisVector i := by
      ext i
      fin_cases i <;> simp [integerBasisVector]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span
        (show integerBasisVector i ∈ rationalIntegerVectorSubmodule from
          integerBasisVector_mem i))

/-- Mathlib Dec 2026: `Submodule.IsLattice.finite` is no longer an instance. -/
instance rationalIntegerVectorSubmodule_finite :
    Module.Finite ℤ rationalIntegerVectorSubmodule :=
  Submodule.IsLattice.finite ℚ rationalIntegerVectorSubmodule

noncomputable def integerScalarUnit (d : ℤ) (hd : d ≠ 0) : ℚˣ :=
  Units.mk0 (d : ℚ) (by exact_mod_cast hd)

noncomputable def unitScalarLinearMap (q : ℚˣ) :
    RationalVector →ₗ[ℤ] RationalVector :=
  LinearMap.restrictScalars ℤ
    (LinearMap.lsmul ℚ RationalVector (q : ℚ))

noncomputable def scaledRationalIntegerVectorSubmodule
    (q : ℚˣ) : Submodule ℤ RationalVector :=
  Submodule.map (unitScalarLinearMap q)
    rationalIntegerVectorSubmodule

theorem scaledRationalIntegerVectorSubmodule_finite (q : ℚˣ) :
    Module.Finite ℤ (scaledRationalIntegerVectorSubmodule q) := by
  exact Module.Finite.map rationalIntegerVectorSubmodule
    (unitScalarLinearMap q)

instance scaledRationalIntegerVectorSubmodule_isLattice (q : ℚˣ) :
    Submodule.IsFullLattice ℚ (scaledRationalIntegerVectorSubmodule q) where
  fg := by
    rw [← Module.Finite.iff_fg]
    exact scaledRationalIntegerVectorSubmodule_finite q
  linearIndepOn _ _ := (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  span_eq_top := by
    apply top_unique
    intro x hx
    have hsum : x = ∑ i, x i • integerBasisVector i := by
      ext i
      fin_cases i <;> simp [integerBasisVector]
    rw [hsum]
    apply Submodule.sum_mem
    intro i hi
    let f := unitScalarLinearMap q
    have hmem : f (integerBasisVector i) ∈
        scaledRationalIntegerVectorSubmodule q := by
      exact Submodule.mem_map_of_mem (integerBasisVector_mem i)
    have hspan : f (integerBasisVector i) ∈
        Submodule.span ℚ
          (scaledRationalIntegerVectorSubmodule q : Set RationalVector) :=
      Submodule.subset_span hmem
    have hscaled := Submodule.smul_mem
      (Submodule.span ℚ
        (scaledRationalIntegerVectorSubmodule q : Set RationalVector))
      ((q : ℚ)⁻¹) hspan
    have hunit : (q : ℚ) ≠ 0 := Units.ne_zero q
    apply Submodule.smul_mem _ (x i)
    simpa [f, unitScalarLinearMap, LinearMap.restrictScalars_apply,
      LinearMap.lsmul_apply, smul_smul, hunit] using hscaled

theorem mem_scaledRationalIntegerVectorSubmodule_iff
    (q : ℚˣ) (x : RationalVector) :
    x ∈ scaledRationalIntegerVectorSubmodule q ↔
      ∃ z ∈ rationalIntegerVectorSubmodule, (q : ℚ) • z = x := by
  change x ∈ Submodule.map (unitScalarLinearMap q)
      rationalIntegerVectorSubmodule ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, hzx⟩
    exact ⟨z, hz, by
      simpa [unitScalarLinearMap] using! hzx⟩
  · rintro ⟨z, hz, hzx⟩
    exact ⟨z, hz, by
      simpa [unitScalarLinearMap] using! hzx⟩

noncomputable def rationalCoordinateToFiniteAdeles :
    ℚ →ₗ[ℤ] RationalFiniteAdeleRing :=
  (IsScalarTower.toAlgHom ℤ ℚ RationalFiniteAdeleRing).toLinearMap

noncomputable def rationalVectorToFiniteAdeles :
    RationalVector →ₗ[ℤ] FiniteAdeleVector :=
  LinearMap.restrictScalars ℤ
    (LinearMap.pi (fun i =>
      (IsScalarTower.toAlgHom ℚ ℚ RationalFiniteAdeleRing).toLinearMap.comp
        (LinearMap.proj i)))

noncomputable def latticeAction (g : FiniteAdeleMatrixGL2) :
    RationalVector →ₗ[ℤ] FiniteAdeleVector where
  toFun := ((LinearMap.restrictScalars ℤ
      (Matrix.mulVecLin
        (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing))).comp
    rationalVectorToFiniteAdeles)
  map_add' x y := by
    exact map_add ((LinearMap.restrictScalars ℤ
      (Matrix.mulVecLin
        (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing))).comp
      rationalVectorToFiniteAdeles) x y
  map_smul' z x := by
    exact map_smul ((LinearMap.restrictScalars ℤ
      (Matrix.mulVecLin
        (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing))).comp
      rationalVectorToFiniteAdeles) z x

noncomputable def rationalAdelicLattice (g : FiniteAdeleMatrixGL2) :
    Submodule ℤ RationalVector :=
  (integralAdeleVectorSubmodule.comap (latticeAction g))

@[simp] theorem unitScalarLinearMap_apply (q : ℚˣ) (x : RationalVector) :
    unitScalarLinearMap q x = (q : ℚ) • x := by
  rfl

@[simp] theorem integerScalarUnit_val (d : ℤ) (hd : d ≠ 0) :
    (integerScalarUnit d hd : ℚˣ) = (d : ℚ) := by
  rfl

theorem latticeAction_apply (g : FiniteAdeleMatrixGL2) (x : RationalVector) :
    latticeAction g x =
      Matrix.mulVec (g⁻¹ : Matrix (Fin 2) (Fin 2)
        RationalFiniteAdeleRing) (rationalVectorToFiniteAdeles x) := by
  rfl

theorem latticeAction_int_smul (g : FiniteAdeleMatrixGL2)
    (d : ℤ) (x : RationalVector) :
    latticeAction g ((d : ℚ) • x) =
      Matrix.mulVec
        (fun i j => algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) *
          (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j)
    (rationalVectorToFiniteAdeles x) := by
  funext i
  rw [latticeAction_apply]
  have hproj (j : Fin 2) :
      ((LinearMap.proj j : RationalVector →ₗ[ℚ] ℚ)
        ((algebraMap ℚ RationalVector) (d : ℚ) * x)) =
        (d : ℚ) * x j := by
    rw [← Algebra.smul_def (R := ℚ) (A := RationalVector),
      LinearMap.map_smul]
    rfl
  simp only [Matrix.mulVec, dotProduct, rationalVectorToFiniteAdeles,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Matrix.mulVecLin_apply, LinearMap.lsmul_apply, Pi.smul_apply]
  simp only [hproj, LinearMap.map_smul, Algebra.smul_def]
  have hcoord (j : Fin 2) :
      (IsScalarTower.toAlgHom ℚ ℚ RationalFiniteAdeleRing).toLinearMap
          ((d : ℚ) * x j) =
        algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) *
          (IsScalarTower.toAlgHom ℚ ℚ RationalFiniteAdeleRing).toLinearMap
            (x j) := by
    change (IsScalarTower.toAlgHom ℚ ℚ RationalFiniteAdeleRing)
        ((d : ℚ) * x j) = _
    rw [map_mul]
    rfl
  have hproj_id (j : Fin 2) :
      (LinearMap.proj j : RationalVector →ₗ[ℚ] ℚ) x = x j := rfl
  simp only [hcoord, hproj_id]
  calc
    ∑ j, (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j *
        (algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) *
          (IsScalarTower.toAlgHom ℚ ℚ RationalFiniteAdeleRing).toLinearMap
            (x j)) =
      ∑ j, algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) *
        ((g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j *
          (IsScalarTower.toAlgHom ℚ ℚ RationalFiniteAdeleRing).toLinearMap
            (x j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) *
        ∑ j, (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j *
          (IsScalarTower.toAlgHom ℚ ℚ RationalFiniteAdeleRing).toLinearMap
            (x j) := by
          rw [Finset.mul_sum]
    _ = ∑ j, algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) *
        (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j *
          (IsScalarTower.toAlgHom ℚ ℚ RationalFiniteAdeleRing).toLinearMap
            (x j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring

theorem rationalVectorToFiniteAdeles_mem_integral
    (x : RationalVector) (hx : x ∈ rationalIntegerVectorSubmodule) :
    ∀ i, (rationalVectorToFiniteAdeles x) i ∈
      rationalFiniteAdeleIntegralSet := by
  intro i
  obtain ⟨z, hz⟩ := hx i
  change algebraMap ℚ RationalFiniteAdeleRing (x i) ∈
    rationalFiniteAdeleIntegralSet
  rw [← hz]
  have hcast : algebraMap ℚ RationalFiniteAdeleRing (z : ℚ) =
      (z : RationalFiniteAdeleRing) := by
    calc
      algebraMap ℚ RationalFiniteAdeleRing (z : ℚ) =
          algebraMap ℚ RationalFiniteAdeleRing
            (algebraMap ℤ ℚ z) := by rfl
      _ = algebraMap ℤ RationalFiniteAdeleRing z :=
        IsScalarTower.algebraMap_apply ℤ ℚ RationalFiniteAdeleRing z
      _ = (z : RationalFiniteAdeleRing) := map_intCast _ _
  rw [hcast]
  exact intCast_mem_integralSet z

theorem integralMatrix_mulVec_mem
    (A : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)
    (hA : ∀ i j, A i j ∈ rationalFiniteAdeleIntegralSet)
    (v : FiniteAdeleVector)
    (hv : ∀ j, v j ∈ rationalFiniteAdeleIntegralSet) :
    ∀ i, (Matrix.mulVec A v) i ∈ rationalFiniteAdeleIntegralSet := by
  intro i
  rw [Matrix.mulVec, dotProduct]
  apply RationalFiniteAdeleIntegralSet.sum_fin_two_mem
  intro j
  exact RationalFiniteAdeleIntegralSet.mul_mem (hA i j) (hv j)

theorem rationalAdelicLattice_mem_iff (g : FiniteAdeleMatrixGL2)
    (x : RationalVector) :
    x ∈ rationalAdelicLattice g ↔
      ∀ i, (Matrix.mulVec (g⁻¹ : Matrix (Fin 2) (Fin 2)
        RationalFiniteAdeleRing) (rationalVectorToFiniteAdeles x)) i ∈
        rationalFiniteAdeleIntegralSet := by
  change latticeAction g x ∈ integralAdeleVectorSubmodule ↔ _
  change (∀ i, (latticeAction g x) i ∈
    rationalFiniteAdeleIntegralSet) ↔ _
  rfl

theorem scaledInteger_le_rationalAdelicLattice
    (g : FiniteAdeleMatrixGL2) (m : ℤ) (hm : m ≠ 0)
    (hgm : ∀ i j : Fin 2,
      algebraMap ℚ RationalFiniteAdeleRing (m : ℚ) *
          (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j ∈
        rationalFiniteAdeleIntegralSet) :
    scaledRationalIntegerVectorSubmodule (integerScalarUnit m hm) ≤
      rationalAdelicLattice g := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ :=
    (mem_scaledRationalIntegerVectorSubmodule_iff
      (integerScalarUnit m hm) x).mp hx
  rw [rationalAdelicLattice_mem_iff]
  rw [← hzx]
  rw [integerScalarUnit_val]
  rw [← latticeAction_apply, latticeAction_int_smul]
  exact integralMatrix_mulVec_mem
    (fun i j => algebraMap ℚ RationalFiniteAdeleRing (m : ℚ) *
      (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j)
    hgm (rationalVectorToFiniteAdeles z)
    (rationalVectorToFiniteAdeles_mem_integral z hz)

theorem rationalVectorToFiniteAdeles_int_smul
    (d : ℤ) (x : RationalVector) :
    rationalVectorToFiniteAdeles ((d : ℚ) • x) =
      (fun i => algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) *
        (rationalVectorToFiniteAdeles x) i) := by
  funext i
  change (IsScalarTower.toAlgHom ℚ ℚ RationalFiniteAdeleRing)
      ((d : ℚ) * x i) = _
  rw [map_mul]
  rfl

theorem scaledMatrix_mul_latticeAction
    (g : FiniteAdeleMatrixGL2) (d : ℤ) (x : RationalVector) :
    Matrix.mulVec
        (fun i j => algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) * g i j)
        (latticeAction g x) =
      (fun i => algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) *
        (rationalVectorToFiniteAdeles x) i) := by
  rw [latticeAction_apply]
  have hscalar :
      (fun i j => algebraMap ℚ RationalFiniteAdeleRing (d : ℚ) * g i j) =
        (algebraMap ℚ RationalFiniteAdeleRing (d : ℚ)) •
          (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) := by
    ext i j
    rfl
  have hmul :
      (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
          (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 :=
    by
      rw [Matrix.inv_eq_right_inv g.val_inv]
      exact g.val_inv
  rw [hscalar, Matrix.smul_mulVec, Matrix.mulVec_mulVec, hmul,
    Matrix.one_mulVec]
  funext i
  rfl

theorem rationalAdelicLattice_le_scaledInteger
    (g : FiniteAdeleMatrixGL2) (n : ℤ) (hn : n ≠ 0)
    (hgn : ∀ i j : Fin 2,
      algebraMap ℚ RationalFiniteAdeleRing (n : ℚ) * g i j ∈
        rationalFiniteAdeleIntegralSet) :
    rationalAdelicLattice g ≤
      scaledRationalIntegerVectorSubmodule
        (integerScalarUnit n hn)⁻¹ := by
  intro x hx
  have hx' : ∀ i, (Matrix.mulVec
      (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)
      (rationalVectorToFiniteAdeles x)) i ∈
        rationalFiniteAdeleIntegralSet :=
    (rationalAdelicLattice_mem_iff g x).mp hx
  have hy : ∀ i, (latticeAction g x) i ∈
      rationalFiniteAdeleIntegralSet := by
    intro i
    rw [latticeAction_apply]
    exact hx' i
  have hscaled := integralMatrix_mulVec_mem
    (fun i j => algebraMap ℚ RationalFiniteAdeleRing (n : ℚ) * g i j)
    hgn (latticeAction g x) hy
  have hrecover :
      Matrix.mulVec
          (fun i j => algebraMap ℚ RationalFiniteAdeleRing (n : ℚ) * g i j)
          (latticeAction g x) =
        rationalVectorToFiniteAdeles ((n : ℚ) • x) := by
    calc
      Matrix.mulVec
          (fun i j => algebraMap ℚ RationalFiniteAdeleRing (n : ℚ) * g i j)
          (latticeAction g x) =
          (fun i => algebraMap ℚ RationalFiniteAdeleRing (n : ℚ) *
            (rationalVectorToFiniteAdeles x) i) :=
        scaledMatrix_mul_latticeAction g n x
      _ = rationalVectorToFiniteAdeles ((n : ℚ) • x) :=
        (rationalVectorToFiniteAdeles_int_smul n x).symm
  let z : RationalVector := (n : ℚ) • x
  have hz : z ∈ rationalIntegerVectorSubmodule := by
    intro i
    have hi : (rationalVectorToFiniteAdeles z) i ∈
        rationalFiniteAdeleIntegralSet := by
      rw [← hrecover]
      exact hscaled i
    change algebraMap ℚ RationalFiniteAdeleRing (z i) ∈
      rationalFiniteAdeleIntegralSet at hi
    have his : (z i).isInt :=
      (rational_mem_finiteAdeleIntegralSet_iff_isInt (z i)).mp hi
    exact ⟨(z i).num, (Rat.eq_num_of_isInt his).symm⟩
  apply (mem_scaledRationalIntegerVectorSubmodule_iff
    ((integerScalarUnit n hn)⁻¹) x).mpr
  refine ⟨z, hz, ?_⟩
  have hqinv : (↑((integerScalarUnit n hn)⁻¹) : ℚ) = (n : ℚ)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, integerScalarUnit_val]
  rw [hqinv]
  dsimp [z]
  rw [smul_smul]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [inv_mul_cancel₀ hnq]
  exact one_smul ℚ x

theorem rationalAdelicLattice_isLattice
    (g : FiniteAdeleMatrixGL2) :
    Submodule.IsFullLattice ℚ (rationalAdelicLattice g) := by
  obtain ⟨n, m, hn, hm, hgn, hmg⟩ :=
    exists_two_sided_matrix_denominators g
  have hmg' : ∀ i j : Fin 2,
      algebraMap ℚ RationalFiniteAdeleRing (m : ℚ) *
          (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)⁻¹ i j ∈
        rationalFiniteAdeleIntegralSet := by
    intro i j
    simpa only [Matrix.GeneralLinearGroup.coe_inv] using! hmg i j
  have hupper := rationalAdelicLattice_le_scaledInteger g n hn hgn
  have hlower := scaledInteger_le_rationalAdelicLattice g m hm hmg'
  refine { toIsLattice := Submodule.IsLattice.of_fg ℚ ?_, span_eq_top := ?_ }
  · rw [← Module.Finite.iff_fg]
    letI : Module.Finite ℤ
        (scaledRationalIntegerVectorSubmodule
          ((integerScalarUnit n hn)⁻¹)) :=
      scaledRationalIntegerVectorSubmodule_finite _
    letI : IsNoetherian ℤ (rationalAdelicLattice g) :=
      isNoetherian_of_le hupper
    infer_instance
  · apply top_unique
    rw [← (scaledRationalIntegerVectorSubmodule_isLattice
      (integerScalarUnit m hm)).span_eq_top]
    exact Submodule.span_mono (fun x hx => hlower hx)

/-! ## A rational basis and the integral half of the adelic factorization

The lattice theorem now supplies an actual rational change of basis.  The
remaining completion argument must still show that its adelic left factor has
an integral inverse; that is deliberately kept separate below. -/

noncomputable def rationalAdelicLatticeBasis (g : FiniteAdeleMatrixGL2) :
    Module.Basis (Fin 2) ℤ (rationalAdelicLattice g) := by
  letI : Submodule.IsFullLattice ℚ (rationalAdelicLattice g) :=
    rationalAdelicLattice_isLattice g
  -- Mathlib Dec 2026: freeness and finiteness of lattices are no longer instances.
  letI : Module.Free ℤ (rationalAdelicLattice g) :=
    Submodule.IsLattice.free ℚ (rationalAdelicLattice g)
  letI : Module.Finite ℤ (rationalAdelicLattice g) :=
    Submodule.IsLattice.finite ℚ (rationalAdelicLattice g)
  exact Module.finBasisOfFinrankEq ℤ (rationalAdelicLattice g) (by
    rw [Submodule.IsLattice.finrank_of_pi ℚ]
    simp)

noncomputable def rationalAdelicLatticeQBasis (g : FiniteAdeleMatrixGL2) :
    Module.Basis (Fin 2) ℚ RationalVector := by
  letI : Submodule.IsFullLattice ℚ (rationalAdelicLattice g) :=
    rationalAdelicLattice_isLattice g
  exact (rationalAdelicLatticeBasis g).extendOfIsLattice ℚ

@[simp] theorem rationalAdelicLatticeQBasis_apply
    (g : FiniteAdeleMatrixGL2) (j : Fin 2) :
    rationalAdelicLatticeQBasis g j =
      (rationalAdelicLatticeBasis g j).val := by
  letI : Submodule.IsFullLattice ℚ (rationalAdelicLattice g) :=
    rationalAdelicLattice_isLattice g
  exact Module.Basis.extendOfIsLattice_apply ℚ
    (rationalAdelicLatticeBasis g) j

noncomputable def rationalAdelicLatticeBasisChangeMatrix
    (g : FiniteAdeleMatrixGL2) :
    Matrix (Fin 2) (Fin 2) ℚ :=
  LinearMap.toMatrix (rationalAdelicLatticeQBasis g)
    (Pi.basisFun ℚ (Fin 2)) LinearMap.id

theorem rationalAdelicLatticeBasisChangeMatrix_det_isUnit
    (g : FiniteAdeleMatrixGL2) :
    IsUnit (rationalAdelicLatticeBasisChangeMatrix g).det := by
  exact LinearEquiv.isUnit_det (LinearEquiv.refl ℚ RationalVector)
    (rationalAdelicLatticeQBasis g) (Pi.basisFun ℚ (Fin 2))

/-- The actual rational matrix whose columns are the chosen lattice basis. -/
noncomputable def rationalAdelicLatticeBasisChange
    (g : FiniteAdeleMatrixGL2) : RationalMatrixGL2 :=
  Matrix.GeneralLinearGroup.mk''
    (rationalAdelicLatticeBasisChangeMatrix g)
    (rationalAdelicLatticeBasisChangeMatrix_det_isUnit g)

theorem rationalAdelicLatticeBasisChange_apply
    (g : FiniteAdeleMatrixGL2) (i j : Fin 2) :
    rationalAdelicLatticeBasisChange g i j =
      (rationalAdelicLatticeQBasis g j) i := by
  change (LinearMap.toMatrix (rationalAdelicLatticeQBasis g)
      (Pi.basisFun ℚ (Fin 2)) LinearMap.id) i j = _
  rw [LinearMap.toMatrix_apply]
  rfl

theorem rationalAdelicLatticeBasisChange_column_mem
    (g : FiniteAdeleMatrixGL2) (j : Fin 2) :
    rationalAdelicLatticeQBasis g j ∈ rationalAdelicLattice g := by
  rw [rationalAdelicLatticeQBasis_apply]
  exact (rationalAdelicLatticeBasis g j).property

/-- The adelic matrix `g⁻¹ q` attached to the chosen rational basis. -/
noncomputable def rationalAdelicLatticeLeftFactor
    (g : FiniteAdeleMatrixGL2) :
    Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing :=
  (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
    (rationalAdelicLatticeBasisChangeMatrix g).map
      (algebraMap ℚ RationalFiniteAdeleRing)

theorem rationalAdelicLatticeLeftFactor_apply
    (g : FiniteAdeleMatrixGL2) (i j : Fin 2) :
    rationalAdelicLatticeLeftFactor g i j =
      (Matrix.mulVec
        (g⁻¹ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)
        (rationalVectorToFiniteAdeles
          (rationalAdelicLatticeQBasis g j))) i := by
  rw [rationalAdelicLatticeLeftFactor, Matrix.mul_apply,
    Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [rationalAdelicLatticeBasisChangeMatrix, Matrix.map_apply,
    LinearMap.toMatrix_apply, LinearMap.id_coe, id_eq]
  rfl

theorem rationalAdelicLatticeLeftFactor_entry_integral
    (g : FiniteAdeleMatrixGL2) (i j : Fin 2) :
    rationalAdelicLatticeLeftFactor g i j ∈
      rationalFiniteAdeleIntegralSet := by
  rw [rationalAdelicLatticeLeftFactor_apply]
  have hj : rationalAdelicLatticeQBasis g j ∈
      rationalAdelicLattice g := by
    rw [rationalAdelicLatticeQBasis_apply]
    exact (rationalAdelicLatticeBasis g j).property
  exact (rationalAdelicLattice_mem_iff g
    (rationalAdelicLatticeQBasis g j)).mp hj i

end VasiuICM.StandardModularFullLevelReduction
