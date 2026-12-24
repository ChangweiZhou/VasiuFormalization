import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleLevel
import RequestProject.Vasiu.StandardModularFiniteAdeleLevel

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Compactness of the integral `GL_2(A_f)` level

The product of all local completion-integer rings is compact.  Integral
invertible two-by-two matrices are represented here by pairs `(A, B)` with
`AB = BA = 1`; this is a closed subspace of a finite power of that compact
product.  Mapping both matrices into the finite adeles gives exactly the
previously constructed integral `GL_2(A_f)` subgroup.

Continuity into the represented-point evaluation topology is proved on an
arbitrary localized coordinate: its value is a polynomial in the entries of
`A`, multiplied by a power of the determinant of `B`.  The level is therefore
the continuous image of a compact space and hence compact.  Together with the
existing openness theorem this makes the full cover level compact open.
-/

open scoped RestrictedProduct
open IsDedekindDomain

namespace VasiuICM
namespace GeneralLinearTwoFiniteAdeleCompactness

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable local instance localContinuousAdd
    (v : HeightOneSpectrum ℤ) :
    ContinuousAdd (v.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable local instance localContinuousMul
    (v : HeightOneSpectrum ℤ) :
    ContinuousMul (v.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The integral-product inclusion as a ring homomorphism. -/
noncomputable def integralRingHom :
    RationalFiniteAdeleIntegralProduct →+* RationalFiniteAdeleRing :=
  { toFun := rationalFiniteAdeleIntegralMap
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
  Matrix (Fin 2) (Fin 2) RationalFiniteAdeleIntegralProduct

noncomputable local instance integralMatrixCompactSpace :
    CompactSpace IntegralMatrix := by
  change CompactSpace (Fin 2 → Fin 2 → RationalFiniteAdeleIntegralProduct)
  infer_instance

/-- Pairs of integral matrices which are mutual inverses. -/
def inversePairSet : Set (IntegralMatrix × IntegralMatrix) :=
  {z | z.1 * z.2 = 1 ∧ z.2 * z.1 = 1}

theorem inversePairSet_isClosed : IsClosed inversePairSet := by
  -- Mathlib Dec 2026: a set of conjunctions no longer unfolds to an intersection by itself.
  rw [inversePairSet, Set.setOf_and]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  · exact isClosed_eq (continuous_snd.mul continuous_fst) continuous_const

noncomputable def InversePairs := inversePairSet

noncomputable local instance inversePairsCompactSpace :
    CompactSpace InversePairs := by
  exact isCompact_iff_compactSpace.mp inversePairSet_isClosed.isCompact

theorem integralRingHom_injective : Function.Injective integralRingHom :=
  rationalFiniteAdeleIntegralMap_injective

/-- Map an integral inverse pair to an invertible matrix over the finite
adeles. -/
noncomputable def inversePairMatrixUnit
    (z : InversePairs) : GeneralLinearTwoFiniteAdeleMatrixGroup :=
  { val := Matrix.map z.1.1 integralRingHom
    inv := Matrix.map z.1.2 integralRingHom
    val_inv := by
      calc
        Matrix.map z.1.1 integralRingHom *
            Matrix.map z.1.2 integralRingHom =
          Matrix.map (z.1.1 * z.1.2) integralRingHom :=
            Matrix.map_mul.symm
        _ = Matrix.map 1 integralRingHom := by rw [z.2.1]
        _ = 1 := by ext i j; simp [Matrix.one_apply]
    inv_val := by
      calc
        Matrix.map z.1.2 integralRingHom *
            Matrix.map z.1.1 integralRingHom =
          Matrix.map (z.1.2 * z.1.1) integralRingHom :=
            Matrix.map_mul.symm
        _ = Matrix.map 1 integralRingHom := by rw [z.2.2]
        _ = 1 := by ext i j; simp [Matrix.one_apply] }

theorem inversePairMatrixUnit_mem (z : InversePairs) :
    generalLinearTwoMatrixIntegral (inversePairMatrixUnit z) := by
  constructor
  · intro i j
    exact ⟨z.1.1 i j, rfl⟩
  · intro i j
    exact ⟨z.1.2 i j, rfl⟩

/-- Every matrix in the integral finite-adelic subgroup lifts to an integral
inverse pair. -/
theorem inversePairMatrixUnit_surjective
    (g : GeneralLinearTwoFiniteAdeleMatrixGroup)
    (hg : generalLinearTwoMatrixIntegral g) :
    ∃ z : InversePairs, inversePairMatrixUnit z = g := by
  choose A hA using fun i j => hg.1 i j
  choose B hB using fun i j => hg.2 i j
  let AM : IntegralMatrix := fun i j => A i j
  let BM : IntegralMatrix := fun i j => B i j
  have hmapA : Matrix.map AM integralRingHom =
      (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) := by
    apply Matrix.ext
    intro i j
    exact hA i j
  have hmapB : Matrix.map BM integralRingHom =
      ((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) := by
    apply Matrix.ext
    intro i j
    exact hB i j
  have hAB : AM * BM = 1 := by
    apply Matrix.map_injective integralRingHom_injective
    calc
      Matrix.map (AM * BM) integralRingHom =
          Matrix.map AM integralRingHom * Matrix.map BM integralRingHom :=
        Matrix.map_mul
      _ = (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
          ((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
            Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) := by
              rw [hmapA, hmapB]
      _ = 1 := g.val_inv
      _ = Matrix.map 1 integralRingHom := by
        ext i j
        simp [Matrix.one_apply]
  have hBA : BM * AM = 1 := by
    apply Matrix.map_injective integralRingHom_injective
    calc
      Matrix.map (BM * AM) integralRingHom =
          Matrix.map BM integralRingHom * Matrix.map AM integralRingHom :=
        Matrix.map_mul
      _ = ((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
            Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
          (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) := by
              rw [hmapA, hmapB]
      _ = 1 := g.inv_val
      _ = Matrix.map 1 integralRingHom := by
        ext i j
        simp [Matrix.one_apply]
  let z : InversePairs := ⟨(AM, BM), hAB, hBA⟩
  refine ⟨z, ?_⟩
  apply Units.ext
  exact hmapA

/-- The represented `GL_2(A_f)` point attached to an integral inverse pair. -/
noncomputable def inversePairPoint
    (z : InversePairs) :
    GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
    (inversePairMatrixUnit z)

theorem firstMatrix_continuous :
    Continuous (fun z : InversePairs =>
      Matrix.map z.1.1 integralRingHom) := by
  apply continuous_matrix
  intro i j
  exact rationalFiniteAdeleIntegralMap_isOpenEmbedding.continuous.comp
    ((continuous_apply j).comp
      ((continuous_apply i).comp
        (continuous_fst.comp continuous_subtype_val)))

theorem secondMatrix_continuous :
    Continuous (fun z : InversePairs =>
      Matrix.map z.1.2 integralRingHom) := by
  apply continuous_matrix
  intro i j
  exact rationalFiniteAdeleIntegralMap_isOpenEmbedding.continuous.comp
    ((continuous_apply j).comp
      ((continuous_apply i).comp
        (continuous_snd.comp continuous_subtype_val)))

theorem polynomialEval_continuous
    (q : GeneralLinearCoordinate.MatrixPolynomial (Fin 2) ℚ) :
    Continuous (fun z : InversePairs =>
      GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ
        (inversePairMatrixUnit z) q) := by
  have hcoords : Continuous (fun z : InversePairs =>
      fun ij : Fin 2 × Fin 2 =>
        (inversePairMatrixUnit z :
          Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) ij.1 ij.2) := by
    exact continuous_pi fun ij => firstMatrix_continuous.matrix_elem ij.1 ij.2
  have h := (MvPolynomial.continuous_eval
    (q.map (algebraMap ℚ RationalFiniteAdeleRing))).comp hcoords
  simpa [GeneralLinearCoordinate.polynomialEval] using! h

theorem inverseDet_continuous :
    Continuous (fun z : InversePairs =>
      Matrix.det (((inversePairMatrixUnit z)⁻¹ :
        GeneralLinearTwoFiniteAdeleMatrixGroup) :
          Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)) := by
  convert secondMatrix_continuous.matrix_det using 1
  all_goals try rfl

/-- Evaluation of a localized `GL_2` coordinate is polynomial in the first
matrix and inverse determinant. -/
theorem inversePairPoint_eval_eq
    (x : GeneralLinearCoordinate.Coordinate (Fin 2) ℚ)
    (z : InversePairs) :
    inversePairPoint z x =
      GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ
          (inversePairMatrixUnit z)
          (IsLocalization.Away.sec
            (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ) x).1 *
        Matrix.det (((inversePairMatrixUnit z)⁻¹ :
          GeneralLinearTwoFiniteAdeleMatrixGroup) :
            Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) ^
          (IsLocalization.Away.sec
            (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ) x).2 := by
  let d := GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ
  let n := (IsLocalization.Away.sec d x).2
  let q := (IsLocalization.Away.sec d x).1
  let g := inversePairMatrixUnit z
  have hsec := IsLocalization.Away.sec_spec d x
  have heval := congrArg
    (GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g) hsec
  have heval' :
      GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x *
          Matrix.det (g : Matrix (Fin 2) (Fin 2)
            RationalFiniteAdeleRing) ^ n =
        GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ g q := by
    simpa [d, n, q,
      GeneralLinearCoordinate.pointOfMatrix_algebraMap,
      GeneralLinearCoordinate.polynomialEval_universalDeterminant] using heval
  have hdet :
      Matrix.det (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
          Matrix.det ((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
            Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 := by
    rw [← Matrix.det_mul]
    rw [show (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
        ((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
          Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 from g.val_inv]
    simp
  change GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x = _
  change _ = GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ g q *
    Matrix.det ((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
      Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) ^ n
  calc
    GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x =
        GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x *
          (Matrix.det (g : Matrix (Fin 2) (Fin 2)
              RationalFiniteAdeleRing) ^ n *
            Matrix.det ((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
              Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) ^ n) := by
                rw [← mul_pow, hdet, one_pow, mul_one]
    _ = (GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x *
          Matrix.det (g : Matrix (Fin 2) (Fin 2)
            RationalFiniteAdeleRing) ^ n) *
        Matrix.det ((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
          Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) ^ n := by
            rw [mul_assoc]
    _ = _ := by rw [heval']

theorem inversePairPoint_eval_continuous
    (x : GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :
    Continuous (fun z : InversePairs => inversePairPoint z x) := by
  let d := GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ
  let n := (IsLocalization.Away.sec d x).2
  let q := (IsLocalization.Away.sec d x).1
  have h := (polynomialEval_continuous q).mul (inverseDet_continuous.pow n)
  convert h using 1
  funext z
  exact inversePairPoint_eval_eq x z

theorem inversePairPoint_continuous :
    @Continuous InversePairs
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      _ generalLinearTwoFiniteAdelePointTopology inversePairPoint := by
  rw [continuous_induced_rng]
  exact continuous_pi fun x => inversePairPoint_eval_continuous x

theorem inversePairPoint_range :
    Set.range inversePairPoint =
      (generalLinearTwoFiniteAdeleIntegralLevel :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points
          RationalFiniteAdeleRing)) := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    change generalLinearTwoMatrixIntegral
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (inversePairPoint z))
    rw [show GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (inversePairPoint z) = inversePairMatrixUnit z by
      exact (GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) ℚ).apply_symm_apply _]
    exact inversePairMatrixUnit_mem z
  · intro hp
    change generalLinearTwoMatrixIntegral
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ p) at hp
    obtain ⟨z, hz⟩ := inversePairMatrixUnit_surjective
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ p) hp
    refine ⟨z, ?_⟩
    apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℚ).injective
    calc
      GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
          (inversePairPoint z) = inversePairMatrixUnit z :=
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv
          (Fin 2) ℚ).apply_symm_apply _
      _ = GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ p := hz

theorem level_isCompact :
    @IsCompact
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      generalLinearTwoFiniteAdelePointTopology
      (generalLinearTwoFiniteAdeleIntegralLevel :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points
          RationalFiniteAdeleRing)) := by
  letI : TopologicalSpace
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
    generalLinearTwoFiniteAdelePointTopology
  rw [← inversePairPoint_range]
  simpa only [Set.image_univ] using!
    (isCompact_univ.image inversePairPoint_continuous)

end GeneralLinearTwoFiniteAdeleCompactness

/-- The actual represented integral `GL_2(A_f)` subgroup is compact. -/
theorem generalLinearTwoFiniteAdeleIntegralLevel_isCompact :
    @IsCompact
      (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing)
      generalLinearTwoFiniteAdelePointTopology
      (generalLinearTwoFiniteAdeleIntegralLevel :
        Set (GeneralLinearTwoFiniteAdeleGroup.Points
          RationalFiniteAdeleRing)) :=
  GeneralLinearTwoFiniteAdeleCompactness.level_isCompact

/-- The packaged standard modular cover level is compact open. -/
theorem generalLinearTwoFiniteAdelicLevel_isCompactOpen :
    FiniteAdelicLevel.IsCompactOpen
      (⟨generalLinearTwoFiniteAdeleIntegralLevel⟩ :
        FiniteAdelicLevel GeneralLinearTwoFiniteAdeleGroup) :=
  ⟨generalLinearTwoFiniteAdeleIntegralLevel_isCompact,
    generalLinearTwoFiniteAdeleIntegralLevel_isOpen⟩

end VasiuICM

#print axioms VasiuICM.GeneralLinearTwoFiniteAdeleCompactness.inversePairPoint_continuous

#print axioms VasiuICM.GeneralLinearTwoFiniteAdeleCompactness.level_isCompact

#print axioms VasiuICM.generalLinearTwoFiniteAdeleIntegralLevel_isCompact

#print axioms VasiuICM.generalLinearTwoFiniteAdelicLevel_isCompactOpen
