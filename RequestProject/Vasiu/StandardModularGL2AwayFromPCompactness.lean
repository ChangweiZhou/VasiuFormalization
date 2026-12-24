import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.MvPolynomial
import RequestProject.Vasiu.StandardModularGL2AwayFromPLevel


/-!
# Compactness of the integral `GL_2(A_f^p)` level

The product of all local completion-integer rings is compact.  Integral
invertible two-by-two matrices are represented here by pairs `(A, B)` with
`AB = BA = 1`; this is a closed subspace of a finite power of that compact
product.  Mapping both matrices into the away-from-`p` adeles gives exactly
the previously constructed integral `GL_2(A_f^p)` subgroup.

Continuity into the represented-point evaluation topology is proved on an
arbitrary localized coordinate: its value is a polynomial in the entries of
`A`, multiplied by a power of the determinant of `B`.  The level is therefore
the continuous image of a compact space and hence compact.  Together with the
existing openness theorem this makes the away-from-`p` cover level compact
open.
-/

open scoped RestrictedProduct
open IsDedekindDomain

namespace VasiuICM
namespace GeneralLinearTwoAwayFromPCompactness

variable {ell : ℕ} {hell : ell.Prime}

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
noncomputable local instance localContinuousAdd
    (v : RationalAwayFromPPlaces ell) :
    ContinuousAdd (v.1.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable local instance localContinuousMul
    (v : RationalAwayFromPPlaces ell) :
    ContinuousMul (v.1.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The integral-product inclusion as a ring homomorphism. -/
noncomputable def integralRingHom :
    (RationalAwayFromPIntegralProduct ell) →+* (RationalAwayFromPAdeleRing ell hell) :=
  { toFun := rationalAwayFromPIntegralMap ell hell
    map_one' := by
      ext v
      rfl
    map_mul' := by
      intro x y
      ext v
      rfl
    map_zero' := by
      ext v
      rfl
    map_add' := by
      intro x y
      ext v
      rfl }

abbrev IntegralMatrix :=
  Matrix (Fin 2) (Fin 2) (RationalAwayFromPIntegralProduct ell)

noncomputable local instance integralMatrixCompactSpace :
    CompactSpace ((IntegralMatrix (ell := ell))) := by
  change CompactSpace (Fin 2 → Fin 2 → (RationalAwayFromPIntegralProduct ell))
  infer_instance

/-- Pairs of integral matrices which are mutual inverses. -/
def inversePairSet : Set ((IntegralMatrix (ell := ell)) × (IntegralMatrix (ell := ell))) :=
  {z | z.1 * z.2 = 1 ∧ z.2 * z.1 = 1}

theorem inversePairSet_isClosed : IsClosed (inversePairSet (ell := ell)) := by
  -- Mathlib Dec 2026: a set of conjunctions no longer unfolds to an intersection by itself.
  rw [inversePairSet, Set.setOf_and]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  · exact isClosed_eq (continuous_snd.mul continuous_fst) continuous_const

noncomputable def InversePairs := (inversePairSet (ell := ell))

noncomputable local instance inversePairsCompactSpace :
    CompactSpace (InversePairs (ell := ell)) := by
  exact isCompact_iff_compactSpace.mp (inversePairSet_isClosed (ell := ell)).isCompact

theorem integralRingHom_injective : Function.Injective (integralRingHom (ell := ell) (hell := hell)) :=
  rationalAwayFromPIntegralMap_injective ell hell

/-- Map an integral inverse pair to an invertible matrix over the finite
adeles. -/
noncomputable def inversePairMatrixUnit
    (z : (InversePairs (ell := ell))) : GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell) :=
  { val := Matrix.map z.1.1 (integralRingHom (ell := ell) (hell := hell))
    inv := Matrix.map z.1.2 (integralRingHom (ell := ell) (hell := hell))
    val_inv := by
      calc
        Matrix.map z.1.1 (integralRingHom (ell := ell) (hell := hell)) *
            Matrix.map z.1.2 (integralRingHom (ell := ell) (hell := hell)) =
          Matrix.map (z.1.1 * z.1.2) (integralRingHom (ell := ell) (hell := hell)) :=
            Matrix.map_mul.symm
        _ = Matrix.map 1 (integralRingHom (ell := ell) (hell := hell)) := by rw [z.2.1]
        _ = 1 := by ext i j; simp [Matrix.one_apply]
    inv_val := by
      calc
        Matrix.map z.1.2 (integralRingHom (ell := ell) (hell := hell)) *
            Matrix.map z.1.1 (integralRingHom (ell := ell) (hell := hell)) =
          Matrix.map (z.1.2 * z.1.1) (integralRingHom (ell := ell) (hell := hell)) :=
            Matrix.map_mul.symm
        _ = Matrix.map 1 (integralRingHom (ell := ell) (hell := hell)) := by rw [z.2.2]
        _ = 1 := by ext i j; simp [Matrix.one_apply] }

theorem inversePairMatrixUnit_mem (z : (InversePairs (ell := ell))) :
    generalLinearTwoAwayFromPMatrixIntegral (q := ell) (hq := hell) (inversePairMatrixUnit (ell := ell) (hell := hell) z) := by
  constructor
  · intro i j
    exact ⟨z.1.1 i j, rfl⟩
  · intro i j
    exact ⟨z.1.2 i j, rfl⟩

/-- Every matrix in the integral finite-adelic subgroup lifts to an integral
inverse pair. -/
theorem inversePairMatrixUnit_surjective
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell))
    (hg : generalLinearTwoAwayFromPMatrixIntegral (q := ell) (hq := hell) g) :
    ∃ z : (InversePairs (ell := ell)), inversePairMatrixUnit (ell := ell) (hell := hell) z = g := by
  choose A hA using fun i j => hg.1 i j
  choose B hB using fun i j => hg.2 i j
  let AM : (IntegralMatrix (ell := ell)) := fun i j => A i j
  let BM : (IntegralMatrix (ell := ell)) := fun i j => B i j
  have hmapA : Matrix.map AM (integralRingHom (ell := ell) (hell := hell)) =
      (g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) := by
    apply Matrix.ext
    intro i j
    exact hA i j
  have hmapB : Matrix.map BM (integralRingHom (ell := ell) (hell := hell)) =
      ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
        Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) := by
    apply Matrix.ext
    intro i j
    exact hB i j
  have hAB : AM * BM = 1 := by
    apply Matrix.map_injective (integralRingHom_injective (ell := ell) (hell := hell))
    calc
      Matrix.map (AM * BM) (integralRingHom (ell := ell) (hell := hell)) =
          Matrix.map AM (integralRingHom (ell := ell) (hell := hell)) * Matrix.map BM (integralRingHom (ell := ell) (hell := hell)) :=
        Matrix.map_mul
      _ = (g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) *
          ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
            Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) := by
              rw [hmapA, hmapB]
      _ = 1 := g.val_inv
      _ = Matrix.map 1 (integralRingHom (ell := ell) (hell := hell)) := by
        ext i j
        simp [Matrix.one_apply]
  have hBA : BM * AM = 1 := by
    apply Matrix.map_injective (integralRingHom_injective (ell := ell) (hell := hell))
    calc
      Matrix.map (BM * AM) (integralRingHom (ell := ell) (hell := hell)) =
          Matrix.map BM (integralRingHom (ell := ell) (hell := hell)) * Matrix.map AM (integralRingHom (ell := ell) (hell := hell)) :=
        Matrix.map_mul
      _ = ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
            Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) *
          (g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) := by
              rw [hmapA, hmapB]
      _ = 1 := g.inv_val
      _ = Matrix.map 1 (integralRingHom (ell := ell) (hell := hell)) := by
        ext i j
        simp [Matrix.one_apply]
  let z : (InversePairs (ell := ell)) := ⟨(AM, BM), hAB, hBA⟩
  refine ⟨z, ?_⟩
  apply Units.ext
  exact hmapA

/-- The represented `GL_2(A_f)` point attached to an integral inverse pair. -/
noncomputable def inversePairPoint
    (z : (InversePairs (ell := ell))) :
    GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell) :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
    (inversePairMatrixUnit (ell := ell) (hell := hell) z)

theorem firstMatrix_continuous :
    Continuous (fun z : (InversePairs (ell := ell)) =>
      Matrix.map z.1.1 (integralRingHom (ell := ell) (hell := hell))) := by
  apply continuous_matrix
  intro i j
  exact (rationalAwayFromPIntegralMap_isOpenEmbedding ell hell).continuous.comp
    ((continuous_apply j).comp
      ((continuous_apply i).comp
        (continuous_fst.comp continuous_subtype_val)))

theorem secondMatrix_continuous :
    Continuous (fun z : (InversePairs (ell := ell)) =>
      Matrix.map z.1.2 (integralRingHom (ell := ell) (hell := hell))) := by
  apply continuous_matrix
  intro i j
  exact (rationalAwayFromPIntegralMap_isOpenEmbedding ell hell).continuous.comp
    ((continuous_apply j).comp
      ((continuous_apply i).comp
        (continuous_snd.comp continuous_subtype_val)))

theorem polynomialEval_continuous
    (q : GeneralLinearCoordinate.MatrixPolynomial (Fin 2) ℚ) :
    Continuous (fun z : (InversePairs (ell := ell)) =>
      GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ
        (inversePairMatrixUnit (ell := ell) (hell := hell) z) q) := by
  have hcoords : Continuous (fun z : (InversePairs (ell := ell)) =>
      fun ij : Fin 2 × Fin 2 =>
        (inversePairMatrixUnit (ell := ell) (hell := hell) z :
          Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) ij.1 ij.2) := by
    exact continuous_pi fun ij => firstMatrix_continuous.matrix_elem ij.1 ij.2
  have h := (MvPolynomial.continuous_eval
    (q.map (algebraMap ℚ (RationalAwayFromPAdeleRing ell hell)))).comp hcoords
  simpa [GeneralLinearCoordinate.polynomialEval] using! h

/-- Exact inverse-matrix readback, isolated from the continuity conversion. -/
theorem inversePairMatrixUnit_inv_matrix (z : InversePairs (ell := ell)) :
    (((inversePairMatrixUnit (ell := ell) (hell := hell) z)⁻¹ :
      GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
      Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) =
    Matrix.map z.1.2 (integralRingHom (ell := ell) (hell := hell)) := rfl

theorem inverseDet_continuous :
    Continuous (fun z : (InversePairs (ell := ell)) =>
      Matrix.det (((inversePairMatrixUnit (ell := ell) (hell := hell) z)⁻¹ :
        GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
          Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell))) := by
  have hfun : (fun z : InversePairs (ell := ell) =>
      Matrix.det (((inversePairMatrixUnit (ell := ell) (hell := hell) z)⁻¹ :
        GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
          Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell))) =
      (fun z : InversePairs (ell := ell) =>
        Matrix.det (Matrix.map z.1.2 (integralRingHom (ell := ell) (hell := hell)))) := by
    funext z
    exact congrArg Matrix.det (inversePairMatrixUnit_inv_matrix z)
  rw [hfun]
  exact (secondMatrix_continuous (ell := ell) (hell := hell)).matrix_det

/-- Evaluation of a localized `GL_2` coordinate is polynomial in the first
matrix and inverse determinant. -/
theorem inversePairPoint_eval_eq
    (x : GeneralLinearCoordinate.Coordinate (Fin 2) ℚ)
    (z : (InversePairs (ell := ell))) :
    inversePairPoint (ell := ell) (hell := hell) z x =
      GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ
          (inversePairMatrixUnit (ell := ell) (hell := hell) z)
          (IsLocalization.Away.sec
            (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ) x).1 *
        Matrix.det (((inversePairMatrixUnit (ell := ell) (hell := hell) z)⁻¹ :
          GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
            Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) ^
          (IsLocalization.Away.sec
            (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ) x).2 := by
  let d := GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ
  let n := (IsLocalization.Away.sec d x).2
  let q := (IsLocalization.Away.sec d x).1
  let g := inversePairMatrixUnit (ell := ell) (hell := hell) z
  have hsec := IsLocalization.Away.sec_spec d x
  have heval := congrArg
    (GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g) hsec
  have heval' :
      GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x *
          Matrix.det (g : Matrix (Fin 2) (Fin 2)
            (RationalAwayFromPAdeleRing ell hell)) ^ n =
        GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ g q := by
    simpa [d, n, q,
      GeneralLinearCoordinate.pointOfMatrix_algebraMap,
      GeneralLinearCoordinate.polynomialEval_universalDeterminant] using heval
  have hdet :
      Matrix.det (g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) *
          Matrix.det ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
            Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) = 1 := by
    rw [← Matrix.det_mul]
    rw [show (g : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) *
        ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
          Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) = 1 from g.val_inv]
    simp
  have hpow :
      Matrix.det (g : Matrix (Fin 2) (Fin 2)
          (RationalAwayFromPAdeleRing ell hell)) ^ n *
        Matrix.det ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup
          (q := ell) (hq := hell)) :
            Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) ^ n =
        1 := by
    calc
      _ = (Matrix.det (g : Matrix (Fin 2) (Fin 2)
              (RationalAwayFromPAdeleRing ell hell)) *
            Matrix.det ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup
              (q := ell) (hq := hell)) :
                Matrix (Fin 2) (Fin 2)
                  (RationalAwayFromPAdeleRing ell hell))) ^ n :=
        (mul_pow _ _ n).symm
      _ = 1 := by rw [hdet, one_pow]
  change GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x = _
  change _ = GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ g q *
    Matrix.det ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
      Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) ^ n
  calc
    GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x =
        GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x *
          (Matrix.det (g : Matrix (Fin 2) (Fin 2)
              (RationalAwayFromPAdeleRing ell hell)) ^ n *
            Matrix.det ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
              Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) ^ n) := by
                rw [hpow, mul_one]
    _ = (GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x *
          Matrix.det (g : Matrix (Fin 2) (Fin 2)
            (RationalAwayFromPAdeleRing ell hell)) ^ n) *
        Matrix.det ((g⁻¹ : GeneralLinearTwoAwayFromPMatrixGroup (q := ell) (hq := hell)) :
          Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing ell hell)) ^ n := by
            exact (mul_assoc _ _ _).symm
    _ = _ := by rw [heval']

theorem inversePairPoint_eval_continuous
    (x : GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :
    Continuous (fun z : (InversePairs (ell := ell)) => inversePairPoint (ell := ell) (hell := hell) z x) := by
  let d := GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ
  let n := (IsLocalization.Away.sec d x).2
  let q := (IsLocalization.Away.sec d x).1
  have h :=
    (polynomialEval_continuous (ell := ell) (hell := hell) q).mul
      ((inverseDet_continuous (ell := ell) (hell := hell)).pow n)
  convert h using 1
  funext z
  exact inversePairPoint_eval_eq (ell := ell) (hell := hell) x z

theorem inversePairPoint_continuous :
    @Continuous (InversePairs (ell := ell))
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell))
      _ (generalLinearTwoAwayFromPPointTopology (q := ell) (hq := hell))
      (inversePairPoint (ell := ell) (hell := hell)) := by
  rw [continuous_induced_rng]
  exact continuous_pi fun x =>
    inversePairPoint_eval_continuous (ell := ell) (hell := hell) x

theorem inversePairPoint_range :
    Set.range (inversePairPoint (ell := ell) (hell := hell)) =
      (generalLinearTwoAwayFromPIntegralLevel (q := ell) (hq := hell) :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing ell hell))) := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    change generalLinearTwoAwayFromPMatrixIntegral (q := ell) (hq := hell)
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (inversePairPoint (ell := ell) (hell := hell) z))
    rw [show GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (inversePairPoint (ell := ell) (hell := hell) z) = inversePairMatrixUnit (ell := ell) (hell := hell) z by
      exact (GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) ℚ).apply_symm_apply _]
    exact inversePairMatrixUnit_mem z
  · intro hp
    change generalLinearTwoAwayFromPMatrixIntegral (q := ell) (hq := hell)
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ p) at hp
    obtain ⟨z, hz⟩ := inversePairMatrixUnit_surjective
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ p) hp
    refine ⟨z, ?_⟩
    apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℚ).injective
    calc
      GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
          (inversePairPoint (ell := ell) (hell := hell) z) = inversePairMatrixUnit (ell := ell) (hell := hell) z :=
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv
          (Fin 2) ℚ).apply_symm_apply _
      _ = GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ p := hz

theorem level_isCompact :
    @IsCompact
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell))
      (generalLinearTwoAwayFromPPointTopology (q := ell) (hq := hell))
      (generalLinearTwoAwayFromPIntegralLevel (q := ell) (hq := hell) :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing ell hell))) := by
  letI : TopologicalSpace
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing ell hell)) :=
    (generalLinearTwoAwayFromPPointTopology (q := ell) (hq := hell))
  rw [← inversePairPoint_range (ell := ell) (hell := hell)]
  simpa only [Set.image_univ] using!
    (isCompact_univ.image
      (inversePairPoint_continuous (ell := ell) (hell := hell)))

end GeneralLinearTwoAwayFromPCompactness

/-- The actual represented integral `GL_2(A_f^p)` subgroup is compact. -/
theorem generalLinearTwoAwayFromPIntegralLevel_isCompact
    (p : ℕ) (hp : p.Prime) :
    @IsCompact
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (generalLinearTwoAwayFromPPointTopology (q := p) (hq := hp))
      (generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) :
        Set (GeneralLinearTwoAwayFromPGroup.Points
          (RationalAwayFromPAdeleRing p hp))) :=
  GeneralLinearTwoAwayFromPCompactness.level_isCompact
    (ell := p) (hell := hp)

/-- The packaged standard modular cover level is compact open. -/
theorem standardModularCoverAwayFromPIntegralLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (standardModularCoverAwayFromPIntegralLevel p hp).IsCompactOpen :=
  ⟨generalLinearTwoAwayFromPIntegralLevel_isCompact p hp,
    generalLinearTwoAwayFromPIntegralLevel_isOpen (q := p) (hq := hp)⟩

end VasiuICM

#print axioms VasiuICM.GeneralLinearTwoAwayFromPCompactness.inversePairPoint_continuous

#print axioms VasiuICM.GeneralLinearTwoAwayFromPCompactness.level_isCompact

#print axioms VasiuICM.generalLinearTwoAwayFromPIntegralLevel_isCompact

#print axioms VasiuICM.standardModularCoverAwayFromPIntegralLevel_isCompactOpen
