import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.MvPolynomial
import RequestProject.Concrete.RepresentedClosedImmersionTopology
import RequestProject.Concrete.GeneralLinearHopf

/-!
# Compact integral levels in represented general linear groups

Let `O → A` be a continuous injective ring homomorphism from a compact
Hausdorff topological ring.  For every finite index type `n`, this module
defines the subgroup of `GL_n(A)` whose matrix and inverse-matrix entries lie
in the image of `O`.  If that image is open, the represented subgroup is open
for the coordinate-evaluation topology.

Compactness is proved from the closed space of pairs of matrices over `O`
which are mutual inverses.  Evaluation of an arbitrary localized `GL_n`
coordinate is expressed as a polynomial in the first matrix and a power of
the determinant of the second, proving continuity of the surjection from
inverse pairs onto the integral subgroup.
-/

namespace VasiuICM
namespace GeneralLinearIntegralCompactness

open GeneralLinearCoordinate

universe u v

set_option linter.unusedSectionVars false

variable {n : Type u} [Fintype n] [DecidableEq n]
variable {O : Type v} [CommRing O]
variable {A : Type v} [CommRing A] [Algebra ℚ A]

noncomputable abbrev Group :=
  GeneralLinearCoordinate.affineGroup n ℚ

abbrev MatrixGroup := Matrix.GeneralLinearGroup n A

noncomputable abbrev pointTopology [TopologicalSpace A] :
    TopologicalSpace ((Group (n := n)).Points A) :=
  AffineGroupHopf.Points.evaluationTopology (Group (n := n)) A

/-- Matrix and inverse-matrix entries lie in the range of the integral ring. -/
def matrixIntegral (ι : O →+* A) (g : MatrixGroup (n := n) (A := A)) : Prop :=
  (∀ i j : n,
    (g : Matrix n n A) i j ∈ RingHom.range ι) ∧
  (∀ i j : n,
    (((g⁻¹ : MatrixGroup (n := n) (A := A)) : Matrix n n A) i j) ∈
      RingHom.range ι)

theorem matrixIntegral_one (ι : O →+* A) :
    matrixIntegral ι (1 : MatrixGroup (n := n) (A := A)) := by
  constructor <;> intro i j
  · by_cases h : i = j
    · simp [h, (RingHom.range ι).one_mem]
    · simp [h, (RingHom.range ι).zero_mem]
  · by_cases h : i = j
    · simp [h, (RingHom.range ι).one_mem]
    · simp [h, (RingHom.range ι).zero_mem]

theorem matrixIntegral_mul (ι : O →+* A)
    {g h : MatrixGroup (n := n) (A := A)}
    (hg : matrixIntegral ι g) (hh : matrixIntegral ι h) :
    matrixIntegral ι (g * h) := by
  constructor
  · intro i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    exact (RingHom.range ι).sum_mem fun r _ =>
      (RingHom.range ι).mul_mem (hg.1 i r) (hh.1 r j)
  · intro i j
    rw [mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    exact (RingHom.range ι).sum_mem fun r _ =>
      (RingHom.range ι).mul_mem (hh.2 i r) (hg.2 r j)

theorem matrixIntegral_inv (ι : O →+* A)
    {g : MatrixGroup (n := n) (A := A)}
    (hg : matrixIntegral ι g) : matrixIntegral ι g⁻¹ := by
  constructor
  · exact hg.2
  · simpa [matrixIntegral] using! hg.1

/-- The integral matrix subgroup of `GL_n(A)`. -/
noncomputable def matrixIntegralSubgroup (ι : O →+* A) :
    Subgroup (MatrixGroup (n := n) (A := A)) where
  carrier := {g | matrixIntegral ι g}
  one_mem' := matrixIntegral_one ι
  mul_mem' := fun hg hh => matrixIntegral_mul ι hg hh
  inv_mem' := fun hg => matrixIntegral_inv ι hg

/-- The corresponding represented-point subgroup. -/
noncomputable def pointIntegralSubgroup (ι : O →+* A) :
    Subgroup ((Group (n := n)).Points A) :=
  Subgroup.comap
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ).toMonoidHom
    (matrixIntegralSubgroup ι)

theorem point_entry
    (g : (Group (n := n)).Points A) (i j : n) :
    (((GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ g :
        MatrixGroup (n := n) (A := A)) : Matrix n n A) i j) =
      g (entry n ℚ i j) :=
  rfl

theorem point_inverse_entry
    (g : (Group (n := n)).Points A) (i j : n) :
    ((((GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ g :
        MatrixGroup (n := n) (A := A))⁻¹ :
          MatrixGroup (n := n) (A := A)) : Matrix n n A) i j) =
      g (HopfAlgebra.antipode ℚ (entry n ℚ i j)) := by
  have h := congrArg
    (fun M : MatrixGroup (n := n) (A := A) => (M : Matrix n n A) i j)
    (map_inv (GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ) g)
  calc
    ((((GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ g :
        MatrixGroup (n := n) (A := A))⁻¹ :
          MatrixGroup (n := n) (A := A)) : Matrix n n A) i j) =
        (((GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ
            (g⁻¹) : MatrixGroup (n := n) (A := A)) : Matrix n n A) i j) :=
      h.symm
    _ = (g⁻¹ : (Group (n := n)).Points A) (entry n ℚ i j) := rfl
    _ = g (HopfAlgebra.antipode ℚ (entry n ℚ i j)) := by
      rw [AffineGroupHopf.Points.inv_apply]

theorem mem_pointIntegralSubgroup_iff
    (ι : O →+* A) (g : (Group (n := n)).Points A) :
    g ∈ pointIntegralSubgroup ι ↔
      (∀ i j : n, g (entry n ℚ i j) ∈ RingHom.range ι) ∧
      (∀ i j : n,
        g (HopfAlgebra.antipode ℚ (entry n ℚ i j)) ∈ RingHom.range ι) := by
  change matrixIntegral ι
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ g) ↔ _
  simp [matrixIntegral, point_entry, point_inverse_entry]

theorem pointIntegralSubgroup_isOpen
    [TopologicalSpace A] (ι : O →+* A)
    (hopen : IsOpen (Set.range ι)) :
    @IsOpen ((Group (n := n)).Points A) (pointTopology (n := n) (A := A))
      (pointIntegralSubgroup (n := n) ι :
        Set ((Group (n := n)).Points A)) := by
  letI : TopologicalSpace ((Group (n := n)).Points A) :=
    pointTopology (n := n) (A := A)
  rw [show
      (pointIntegralSubgroup (n := n) ι :
        Set ((Group (n := n)).Points A)) =
        {g |
          (∀ i j : n, g (entry n ℚ i j) ∈ Set.range ι) ∧
          (∀ i j : n,
            g (HopfAlgebra.antipode ℚ (entry n ℚ i j)) ∈ Set.range ι)} by
      ext g
      exact mem_pointIntegralSubgroup_iff ι g]
  rw [Set.setOf_and]
  apply IsOpen.inter
  · change IsOpen
      {g : (Group (n := n)).Points A |
        ∀ i j : n, g (entry n ℚ i j) ∈ Set.range ι}
    rw [show
        {g : (Group (n := n)).Points A |
          ∀ i j : n, g (entry n ℚ i j) ∈ Set.range ι} =
          ⋂ i : n, ⋂ j : n,
            {g : (Group (n := n)).Points A |
              g (entry n ℚ i j) ∈ Set.range ι} by
        ext g
        simp]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact hopen.preimage
      (AffineGroupHopf.Points.evaluation_continuous
        (Group (n := n)) A (entry n ℚ i j))
  · change IsOpen
      {g : (Group (n := n)).Points A |
        ∀ i j : n,
          g (HopfAlgebra.antipode ℚ (entry n ℚ i j)) ∈ Set.range ι}
    rw [show
        {g : (Group (n := n)).Points A |
          ∀ i j : n,
            g (HopfAlgebra.antipode ℚ (entry n ℚ i j)) ∈ Set.range ι} =
          ⋂ i : n, ⋂ j : n,
            {g : (Group (n := n)).Points A |
              g (HopfAlgebra.antipode ℚ (entry n ℚ i j)) ∈ Set.range ι} by
        ext g
        simp]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact hopen.preimage
      (AffineGroupHopf.Points.evaluation_continuous
        (Group (n := n)) A
        (HopfAlgebra.antipode ℚ (entry n ℚ i j)))

section Compactness

variable [TopologicalSpace O] [IsTopologicalRing O]
  [CompactSpace O] [T2Space O]
variable [TopologicalSpace A] [IsTopologicalRing A]

abbrev IntegralMatrix := Matrix n n O

noncomputable local instance integralMatrixCompactSpace :
    CompactSpace (IntegralMatrix (n := n) (O := O)) := by
  change CompactSpace (n → n → O)
  infer_instance

/-- Pairs of integral matrices which are mutual inverses. -/
def inversePairSet :
    Set (IntegralMatrix (n := n) (O := O) ×
      IntegralMatrix (n := n) (O := O)) :=
  {z | z.1 * z.2 = 1 ∧ z.2 * z.1 = 1}

theorem inversePairSet_isClosed :
    IsClosed (inversePairSet (n := n) (O := O)) := by
  rw [inversePairSet, Set.setOf_and]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  · exact isClosed_eq (continuous_snd.mul continuous_fst) continuous_const

noncomputable def InversePairs := inversePairSet (n := n) (O := O)

noncomputable local instance inversePairsCompactSpace :
    CompactSpace (InversePairs (n := n) (O := O)) := by
  exact isCompact_iff_compactSpace.mp
    (inversePairSet_isClosed (n := n) (O := O)).isCompact

/-- Map an integral inverse pair to an invertible matrix over `A`. -/
noncomputable def inversePairMatrixUnit
    (ι : O →+* A) (z : InversePairs (n := n) (O := O)) :
    MatrixGroup (n := n) (A := A) :=
  { val := Matrix.map z.1.1 ι
    inv := Matrix.map z.1.2 ι
    val_inv := by
      calc
        Matrix.map z.1.1 ι * Matrix.map z.1.2 ι =
            Matrix.map (z.1.1 * z.1.2) ι := Matrix.map_mul.symm
        _ = Matrix.map 1 ι := by rw [z.2.1]
        _ = 1 := by ext i j; simp [Matrix.one_apply]
    inv_val := by
      calc
        Matrix.map z.1.2 ι * Matrix.map z.1.1 ι =
            Matrix.map (z.1.2 * z.1.1) ι := Matrix.map_mul.symm
        _ = Matrix.map 1 ι := by rw [z.2.2]
        _ = 1 := by ext i j; simp [Matrix.one_apply] }

theorem inversePairMatrixUnit_mem
    (ι : O →+* A) (z : InversePairs (n := n) (O := O)) :
    matrixIntegral ι (inversePairMatrixUnit ι z) := by
  constructor
  · intro i j
    exact ⟨z.1.1 i j, rfl⟩
  · intro i j
    exact ⟨z.1.2 i j, rfl⟩

/-- Every integral invertible matrix lifts to an integral inverse pair. -/
theorem inversePairMatrixUnit_surjective
    (ι : O →+* A) (hι : Function.Injective ι)
    (g : MatrixGroup (n := n) (A := A)) (hg : matrixIntegral ι g) :
    ∃ z : InversePairs (n := n) (O := O),
      inversePairMatrixUnit ι z = g := by
  choose a ha using fun i j => hg.1 i j
  choose b hb using fun i j => hg.2 i j
  let M : IntegralMatrix (n := n) (O := O) := fun i j => a i j
  let N : IntegralMatrix (n := n) (O := O) := fun i j => b i j
  have hmapM : Matrix.map M ι = (g : Matrix n n A) := by
    apply Matrix.ext
    intro i j
    exact ha i j
  have hmapN : Matrix.map N ι =
      ((g⁻¹ : MatrixGroup (n := n) (A := A)) : Matrix n n A) := by
    apply Matrix.ext
    intro i j
    exact hb i j
  have hMN : M * N = 1 := by
    apply Matrix.map_injective hι
    calc
      Matrix.map (M * N) ι = Matrix.map M ι * Matrix.map N ι :=
        Matrix.map_mul
      _ = (g : Matrix n n A) *
          ((g⁻¹ : MatrixGroup (n := n) (A := A)) : Matrix n n A) := by
        rw [hmapM, hmapN]
      _ = 1 := g.val_inv
      _ = Matrix.map 1 ι := by
        ext i j
        simp [Matrix.one_apply]
  have hNM : N * M = 1 := by
    apply Matrix.map_injective hι
    calc
      Matrix.map (N * M) ι = Matrix.map N ι * Matrix.map M ι :=
        Matrix.map_mul
      _ = ((g⁻¹ : MatrixGroup (n := n) (A := A)) : Matrix n n A) *
          (g : Matrix n n A) := by
        rw [hmapM, hmapN]
      _ = 1 := g.inv_val
      _ = Matrix.map 1 ι := by
        ext i j
        simp [Matrix.one_apply]
  let z : InversePairs (n := n) (O := O) := ⟨(M, N), hMN, hNM⟩
  refine ⟨z, ?_⟩
  apply Units.ext
  exact hmapM

/-- The represented `GL_n(A)` point attached to an integral inverse pair. -/
noncomputable def inversePairPoint
    (ι : O →+* A) (z : InversePairs (n := n) (O := O)) :
    (Group (n := n)).Points A :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ).symm
    (inversePairMatrixUnit ι z)

theorem firstMatrix_continuous
    (ι : O →+* A) (hι : Continuous ι) :
    Continuous (fun z : InversePairs (n := n) (O := O) =>
      Matrix.map z.1.1 ι) := by
  apply continuous_matrix
  intro i j
  exact hι.comp
    ((continuous_apply j).comp
      ((continuous_apply i).comp
        (continuous_fst.comp continuous_subtype_val)))

theorem secondMatrix_continuous
    (ι : O →+* A) (hι : Continuous ι) :
    Continuous (fun z : InversePairs (n := n) (O := O) =>
      Matrix.map z.1.2 ι) := by
  apply continuous_matrix
  intro i j
  exact hι.comp
    ((continuous_apply j).comp
      ((continuous_apply i).comp
        (continuous_snd.comp continuous_subtype_val)))

theorem polynomialEval_continuous
    (ι : O →+* A) (hι : Continuous ι)
    (q : GeneralLinearCoordinate.MatrixPolynomial n ℚ) :
    Continuous (fun z : InversePairs (n := n) (O := O) =>
      GeneralLinearCoordinate.polynomialEval n ℚ
        (inversePairMatrixUnit ι z) q) := by
  have hcoords : Continuous
      (fun z : InversePairs (n := n) (O := O) =>
        fun ij : n × n =>
          (inversePairMatrixUnit ι z : Matrix n n A) ij.1 ij.2) := by
    exact continuous_pi fun ij =>
      (firstMatrix_continuous ι hι).matrix_elem ij.1 ij.2
  have h := (MvPolynomial.continuous_eval
    (q.map (algebraMap ℚ A))).comp hcoords
  simpa [GeneralLinearCoordinate.polynomialEval] using! h

theorem inverseDet_continuous
    (ι : O →+* A) (hι : Continuous ι) :
    Continuous (fun z : InversePairs (n := n) (O := O) =>
      Matrix.det (((inversePairMatrixUnit ι z)⁻¹ :
        MatrixGroup (n := n) (A := A)) : Matrix n n A)) := by
  convert (secondMatrix_continuous ι hι).matrix_det using 1 <;> first | rfl | infer_instance | (funext z; rfl)

/-- Evaluation of a localized `GL_n` coordinate is polynomial in the first
matrix and the inverse determinant. -/
theorem inversePairPoint_eval_eq
    (ι : O →+* A) (x : GeneralLinearCoordinate.Coordinate n ℚ)
    (z : InversePairs (n := n) (O := O)) :
    inversePairPoint ι z x =
      GeneralLinearCoordinate.polynomialEval n ℚ
          (inversePairMatrixUnit ι z)
          (IsLocalization.Away.sec
            (GeneralLinearCoordinate.universalDeterminant n ℚ) x).1 *
        Matrix.det (((inversePairMatrixUnit ι z)⁻¹ :
          MatrixGroup (n := n) (A := A)) : Matrix n n A) ^
          (IsLocalization.Away.sec
            (GeneralLinearCoordinate.universalDeterminant n ℚ) x).2 := by
  let d := GeneralLinearCoordinate.universalDeterminant n ℚ
  let m := (IsLocalization.Away.sec d x).2
  let q := (IsLocalization.Away.sec d x).1
  let g := inversePairMatrixUnit ι z
  have hsec := IsLocalization.Away.sec_spec d x
  have heval := congrArg
    (GeneralLinearCoordinate.pointOfMatrix n ℚ g) hsec
  have heval' :
      GeneralLinearCoordinate.pointOfMatrix n ℚ g x *
          Matrix.det (g : Matrix n n A) ^ m =
        GeneralLinearCoordinate.polynomialEval n ℚ g q := by
    simpa [d, m, q,
      GeneralLinearCoordinate.pointOfMatrix_algebraMap,
      GeneralLinearCoordinate.polynomialEval_universalDeterminant] using heval
  have hdet :
      Matrix.det (g : Matrix n n A) *
          Matrix.det ((g⁻¹ : MatrixGroup (n := n) (A := A)) :
            Matrix n n A) = 1 := by
    rw [← Matrix.det_mul]
    rw [show (g : Matrix n n A) *
        ((g⁻¹ : MatrixGroup (n := n) (A := A)) : Matrix n n A) = 1
      from g.val_inv]
    simp
  have hpow :
      Matrix.det (g : Matrix n n A) ^ m *
        Matrix.det ((g⁻¹ : MatrixGroup (n := n) (A := A)) :
          Matrix n n A) ^ m = 1 := by
    calc
      _ = (Matrix.det (g : Matrix n n A) *
            Matrix.det ((g⁻¹ : MatrixGroup (n := n) (A := A)) :
              Matrix n n A)) ^ m := (mul_pow _ _ m).symm
      _ = 1 := by rw [hdet, one_pow]
  change GeneralLinearCoordinate.pointOfMatrix n ℚ g x = _
  change _ = GeneralLinearCoordinate.polynomialEval n ℚ g q *
    Matrix.det ((g⁻¹ : MatrixGroup (n := n) (A := A)) :
      Matrix n n A) ^ m
  calc
    GeneralLinearCoordinate.pointOfMatrix n ℚ g x =
        GeneralLinearCoordinate.pointOfMatrix n ℚ g x *
          (Matrix.det (g : Matrix n n A) ^ m *
            Matrix.det ((g⁻¹ : MatrixGroup (n := n) (A := A)) :
              Matrix n n A) ^ m) := by rw [hpow, mul_one]
    _ = (GeneralLinearCoordinate.pointOfMatrix n ℚ g x *
          Matrix.det (g : Matrix n n A) ^ m) *
        Matrix.det ((g⁻¹ : MatrixGroup (n := n) (A := A)) :
          Matrix n n A) ^ m := (mul_assoc _ _ _).symm
    _ = _ := by rw [heval']

theorem inversePairPoint_eval_continuous
    (ι : O →+* A) (hι : Continuous ι)
    (x : GeneralLinearCoordinate.Coordinate n ℚ) :
    Continuous (fun z : InversePairs (n := n) (O := O) =>
      inversePairPoint ι z x) := by
  let d := GeneralLinearCoordinate.universalDeterminant n ℚ
  let m := (IsLocalization.Away.sec d x).2
  let q := (IsLocalization.Away.sec d x).1
  have h := (polynomialEval_continuous ι hι q).mul
    ((inverseDet_continuous ι hι).pow m)
  convert h using 1
  funext z
  exact inversePairPoint_eval_eq ι x z

theorem inversePairPoint_continuous
    (ι : O →+* A) (hι : Continuous ι) :
    @Continuous (InversePairs (n := n) (O := O))
      ((Group (n := n)).Points A) _ (pointTopology (n := n) (A := A))
      (inversePairPoint ι) := by
  rw [continuous_induced_rng]
  exact continuous_pi fun x => inversePairPoint_eval_continuous ι hι x

theorem inversePairPoint_range
    (ι : O →+* A) (hι : Function.Injective ι) :
    Set.range (inversePairPoint ι) =
      (pointIntegralSubgroup (n := n) ι :
        Set ((Group (n := n)).Points A)) := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    change matrixIntegral ι
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ
        (inversePairPoint ι z))
    rw [show GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ
        (inversePairPoint ι z) = inversePairMatrixUnit ι z by
      exact (GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ).apply_symm_apply _]
    exact inversePairMatrixUnit_mem ι z
  · intro hg
    change matrixIntegral ι
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ g) at hg
    obtain ⟨z, hz⟩ := inversePairMatrixUnit_surjective ι hι
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ g) hg
    refine ⟨z, ?_⟩
    apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ).injective
    calc
      GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ
          (inversePairPoint ι z) = inversePairMatrixUnit ι z :=
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ).apply_symm_apply _
      _ = GeneralLinearCoordinate.affineGroupPointsMulEquiv n ℚ g := hz

/-- The represented integral `GL_n(A)` subgroup is compact. -/
theorem pointIntegralSubgroup_isCompact
    (ι : O →+* A) (hιinj : Function.Injective ι)
    (hιcont : Continuous ι) :
    @IsCompact ((Group (n := n)).Points A)
      (pointTopology (n := n) (A := A))
      (pointIntegralSubgroup (n := n) ι :
        Set ((Group (n := n)).Points A)) := by
  letI : TopologicalSpace ((Group (n := n)).Points A) :=
    pointTopology (n := n) (A := A)
  rw [← inversePairPoint_range ι hιinj]
  simpa only [Set.image_univ] using!
    (isCompact_univ.image (inversePairPoint_continuous ι hιcont))

end Compactness

end GeneralLinearIntegralCompactness
end VasiuICM
