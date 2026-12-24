import RequestProject.Vasiu.ModularCurveCMCocharacterDescent
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import Mathlib.Algebra.Group.Subgroup.Ker
import RequestProject.Vasiu.ComplexMultiplicationTorus

/-!
# Restriction of scalars for the actual standard CM field

For Vasiu section 2.7, identify the functor A ↦ (Q(i) ⊗[Q] A)ˣ with
the fixed represented rational CM torus. The field is the existing embedded
cocharacter field, not a newly chosen quadratic extension. Its quadratic
basis, scalar extension, matrix representation, and exact unit image are
proved before constructing the equivalence. Naturality holds for every
homomorphism of commutative Q-algebras, without reducedness assumptions.

This constructs the restriction-of-scalars identification. Identifying the
rational map with the conjugate-cocharacter product, and CM Galois
reciprocity, remain separate theorems.
-/

namespace VasiuICM.CMRestrictionOfScalars
open CMCocharacterDescent
noncomputable section
abbrev QI := QuadraticAlgebra ℚ (-1) 0
local instance : Fact (∀ r : ℚ, r^2 ≠ -1+0*r) := ⟨by
  intro r h
  have := sq_nonneg r
  nlinarith⟩
local instance : Algebra ℚ QI := QuadraticAlgebra.instAlgebra

def toComplex : QI →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I, by simp [Complex.I_mul_I]⟩
def toCMField : QI →ₐ[ℚ] K :=
  QuadraticAlgebra.lift ⟨imaginary, by rw [imaginary_sq]; simp⟩

theorem toComplex_apply (z : QI) :
    toComplex z = (z.re : ℂ)+(z.im : ℂ)*Complex.I := by
  simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]

theorem toCMField_complex (z : QI) : (toCMField z : ℂ) = toComplex z := by
  change (((z.re • (1:K)+z.im • imaginary : K) : ℂ)) = _
  rw [toComplex_apply]
  change ((z.re • (1 : DeligneComplexSplitting.specialCocharacterField) +
    z.im • (⟨Complex.I, IntermediateField.subset_adjoin ℚ _
      (Set.mem_singleton _)⟩ : DeligneComplexSplitting.specialCocharacterField) :
      DeligneComplexSplitting.specialCocharacterField) : ℂ) = _
  simp only [IntermediateField.coe_add, IntermediateField.coe_smul,
    IntermediateField.coe_one]
  simp [Algebra.smul_def]

theorem toComplex_fieldRange :
    toComplex.fieldRange = DeligneComplexSplitting.specialCocharacterField := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    change toComplex z ∈ _
    rw [toComplex_apply]
    exact IntermediateField.add_mem _ (IntermediateField.algebraMap_mem _ z.re)
      (IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ z.im)
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)))
  · change IntermediateField.adjoin ℚ {Complex.I} ≤ toComplex.fieldRange
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    refine ⟨⟨0,1⟩,?_⟩
    simp [toComplex_apply]

theorem toCMField_bijective : Function.Bijective toCMField := by
  refine ⟨toCMField.injective,?_⟩
  intro z
  have hz : (z:ℂ) ∈ toComplex.fieldRange := by
    rw [toComplex_fieldRange]
    exact z.property
  obtain ⟨w,hw⟩ := hz
  refine ⟨w,?_⟩
  apply Subtype.ext
  exact (toCMField_complex w).trans hw

/-- The actual cocharacter field is the quadratic algebra with generator i. -/
def quadraticFieldEquiv : QI ≃ₐ[ℚ] K :=
  AlgEquiv.ofBijective toCMField toCMField_bijective

def cmFieldBasis : Module.Basis (Fin 2) ℚ K :=
  (QuadraticAlgebra.basis (-1:ℚ) 0).map quadraticFieldEquiv.toLinearEquiv

theorem cmFieldBasis_zero : cmFieldBasis 0 = 1 := by
  simp [cmFieldBasis, QuadraticAlgebra.basis, Module.Basis.map_apply,
    QuadraticAlgebra.linearEquivTuple,
    quadraticFieldEquiv, toCMField, QuadraticAlgebra.lift]
  all_goals simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
theorem cmFieldBasis_one : cmFieldBasis 1 = imaginary := by
  simp [cmFieldBasis, QuadraticAlgebra.basis, Module.Basis.map_apply,
    QuadraticAlgebra.linearEquivTuple,
    quadraticFieldEquiv, toCMField, QuadraticAlgebra.lift]

end
end VasiuICM.CMRestrictionOfScalars


open scoped TensorProduct QuadraticAlgebra
namespace VasiuICM.CMRestrictionOfScalars
noncomputable section
variable (A : Type*) [CommRing A] [Algebra ℚ A]
abbrev QA := QuadraticAlgebra A (-1) 0

def extendCoefficients : QI →ₐ[ℚ] QA A :=
  QuadraticAlgebra.lift ⟨⟨0,1⟩, by ext <;> simp⟩

def tensorToQuadratic : A ⊗[ℚ] QI →ₐ[A] QA A :=
  Algebra.TensorProduct.lift (Algebra.ofId A (QA A)) (extendCoefficients A)
    (fun _ _ => Commute.all _ _)

def quadraticToTensor : QA A →ₐ[A] A ⊗[ℚ] QI :=
  QuadraticAlgebra.lift ⟨1 ⊗ₜ[ℚ] (⟨0,1⟩ : QI), by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have h : (⟨0,1⟩ : QI) * ⟨0,1⟩ = -1 := by ext <;> simp
    rw [h]
    simp [TensorProduct.tmul_neg, TensorProduct.neg_tmul,
      ← Algebra.TensorProduct.one_def, Algebra.smul_def]⟩

theorem tensorToQuadratic_omega :
    tensorToQuadratic A (1 ⊗ₜ[ℚ] (⟨0,1⟩ : QI)) = ⟨0,1⟩ := by
  simp [tensorToQuadratic, extendCoefficients, QuadraticAlgebra.lift]

theorem quadraticToTensor_extend (z : QI) :
    quadraticToTensor A (extendCoefficients A z) = 1 ⊗ₜ[ℚ] z := by
  have h : ((quadraticToTensor A).restrictScalars ℚ).comp (extendCoefficients A) =
      (Algebra.TensorProduct.includeRight : QI →ₐ[ℚ] A ⊗[ℚ] QI) := by
    apply QuadraticAlgebra.algHom_ext
    simp [quadraticToTensor, extendCoefficients, QuadraticAlgebra.lift,
      QuadraticAlgebra.omega]
  exact DFunLike.congr_fun h z

theorem tensorToQuadratic_left_inv :
    Function.LeftInverse (quadraticToTensor A) (tensorToQuadratic A) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a z =>
    change quadraticToTensor A (algebraMap A (QA A) a * extendCoefficients A z) = _
    rw [map_mul, AlgHom.commutes, quadraticToTensor_extend]
    simp
  | add x y hx hy => simp [hx, hy]

theorem tensorToQuadratic_right_inv :
    Function.RightInverse (quadraticToTensor A) (tensorToQuadratic A) := by
  have h : (tensorToQuadratic A).comp (quadraticToTensor A) = AlgHom.id A (QA A) := by
    apply QuadraticAlgebra.algHom_ext
    simpa [quadraticToTensor, QuadraticAlgebra.lift] using! tensorToQuadratic_omega A
  exact fun x => DFunLike.congr_fun h x

/-- The two-coordinate description persists after arbitrary scalar extension. -/
def quadraticBaseChangeEquiv : A ⊗[ℚ] QI ≃ₐ[A] QA A :=
  AlgEquiv.ofAlgHom (tensorToQuadratic A) (quadraticToTensor A)
    (AlgHom.ext (tensorToQuadratic_right_inv A))
    (AlgHom.ext (tensorToQuadratic_left_inv A))

end
end VasiuICM.CMRestrictionOfScalars


open scoped QuadraticAlgebra Matrix
namespace VasiuICM.CMRestrictionOfScalars
noncomputable section
variable (A : Type*) [CommRing A]

def quadraticMatrix : QA A →+* Matrix (Fin 2) (Fin 2) A where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quadraticMatrix_injective : Function.Injective (quadraticMatrix A) := by
  intro z w h
  apply QuadraticAlgebra.ext
  · exact congrArg (fun M => M 0 0) h
  · exact congrArg (fun M => M 1 0) h

theorem quadraticMatrix_det (z : QA A) : (quadraticMatrix A z).det = z.norm := by
  simp [quadraticMatrix, Matrix.det_fin_two, QuadraticAlgebra.norm]

def quadraticMatrixUnits : (QA A)ˣ →* Matrix.GeneralLinearGroup (Fin 2) A :=
  Units.map (quadraticMatrix A).toMonoidHom

theorem quadraticMatrixUnits_injective : Function.Injective (quadraticMatrixUnits A) := by
  intro z w h
  apply Units.ext
  apply quadraticMatrix_injective A
  exact congrArg Units.val h

/-- Invertibility of the CM matrix is equivalent to invertibility in the quadratic algebra. -/
theorem mem_quadraticMatrixUnits_range_iff
    (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    g ∈ (quadraticMatrixUnits A).range ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro h
    let z : QA A := ⟨g 0 0, g 1 0⟩
    have hm : quadraticMatrix A z = (g : Matrix (Fin 2) (Fin 2) A) := by
      ext i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact h.2.symm
      · rfl
      · exact h.1
    have hn : IsUnit z.norm := by
      rw [← quadraticMatrix_det, hm]
      exact ⟨Matrix.GeneralLinearGroup.det g, rfl⟩
    obtain ⟨u, hu⟩ := (QuadraticAlgebra.isUnit_iff_norm_isUnit (x := z)).mpr hn
    refine ⟨u, Units.ext ?_⟩
    change quadraticMatrix A (u : QA A) = _
    rw [hu, hm]

variable [Algebra ℚ A]

def torusMatrix : (ComplexMultiplicationTorus.affineGroup ℚ).Points A →*
    Matrix.GeneralLinearGroup (Fin 2) A :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).toMonoidHom.comp
    (AffineGroupHopf.Hom.pointsMap (ComplexMultiplicationTorus.inclusion ℚ))

theorem torusMatrix_injective : Function.Injective (torusMatrix A) :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).injective.comp
    ((ComplexMultiplicationTorus.closedSubgroup ℚ).inclusion_pointsMap_injective A)

theorem torusMatrix_range : (torusMatrix A).range = (quadraticMatrixUnits A).range := by
  ext g
  rw [mem_quadraticMatrixUnits_range_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact (ComplexMultiplicationTorus.mem_closedSubgroup_points_iff_matrix_shape ℚ _).mp
      ⟨t, rfl⟩
  · intro h
    let p := (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm g
    have hp : p ∈ (ComplexMultiplicationTorus.closedSubgroup ℚ).points A := by
      apply (ComplexMultiplicationTorus.mem_closedSubgroup_points_iff_matrix_shape ℚ p).mpr
      simpa [p] using! h
    obtain ⟨t, ht⟩ := hp
    change AffineGroupHopf.Hom.pointsMap (ComplexMultiplicationTorus.inclusion ℚ) t = p at ht
    refine ⟨t, ?_⟩
    change GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      (AffineGroupHopf.Hom.pointsMap (ComplexMultiplicationTorus.inclusion ℚ) t) = g
    rw [ht]
    exact (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).apply_symm_apply g

def quadraticUnitsTorusEquiv : (QA A)ˣ ≃*
    (ComplexMultiplicationTorus.affineGroup ℚ).Points A :=
  (MonoidHom.ofInjective (quadraticMatrixUnits_injective A)).trans
    ((MulEquiv.subgroupCongr (torusMatrix_range A).symm).trans
      (MonoidHom.ofInjective (torusMatrix_injective A)).symm)

theorem quadraticUnitsTorusEquiv_matrix (u : (QA A)ˣ) :
    torusMatrix A (quadraticUnitsTorusEquiv A u) = quadraticMatrixUnits A u := by
  change (((MonoidHom.ofInjective (torusMatrix_injective A))
    ((MonoidHom.ofInjective (torusMatrix_injective A)).symm
      ((MulEquiv.subgroupCongr (torusMatrix_range A).symm)
        ((MonoidHom.ofInjective (quadraticMatrixUnits_injective A)) u)))) :
        Matrix.GeneralLinearGroup (Fin 2) A) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

def cmTensorEquiv : CMCocharacterDescent.K ⊗[ℚ] A ≃ₐ[ℚ] QA A :=
  (Algebra.TensorProduct.comm ℚ CMCocharacterDescent.K A).trans
    (((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) quadraticFieldEquiv.symm).trans
      (quadraticBaseChangeEquiv A)).restrictScalars ℚ)

/-- The restriction-of-scalars unit functor is the fixed represented CM torus. -/
def restrictionOfScalarsPointsEquiv : (CMCocharacterDescent.K ⊗[ℚ] A)ˣ ≃*
    ModularCurveCMSpecialPair.rationalTorus.Points A :=
  (Units.mapEquiv (cmTensorEquiv A).toMulEquiv).trans (quadraticUnitsTorusEquiv A)

theorem restrictionOfScalarsPointsEquiv_matrix (u : (CMCocharacterDescent.K ⊗[ℚ] A)ˣ) :
    (torusMatrix A (restrictionOfScalarsPointsEquiv A u) : Matrix (Fin 2) (Fin 2) A) =
      quadraticMatrix A (cmTensorEquiv A (u : CMCocharacterDescent.K ⊗[ℚ] A)) := by
  exact congrArg Units.val (quadraticUnitsTorusEquiv_matrix A
    (Units.mapEquiv (cmTensorEquiv A).toMulEquiv u))

theorem cmTensorEquiv_tmul (k : CMCocharacterDescent.K) (a : A) :
    cmTensorEquiv A (k ⊗ₜ[ℚ] a) =
      ⟨a * algebraMap ℚ A (quadraticFieldEquiv.symm k).re,
        a * algebraMap ℚ A (quadraticFieldEquiv.symm k).im⟩ := by
  change tensorToQuadratic A (a ⊗ₜ[ℚ] quadraticFieldEquiv.symm k) = _
  have hr (r : ℚ) : algebraMap ℚ (QA A) r = ⟨algebraMap ℚ A r, 0⟩ := rfl
  -- Mathlib Dec 2026: `Algebra.smul_def` with `hr` loops in simp; finish by hand.
  ext <;> simp [tensorToQuadratic, extendCoefficients, QuadraticAlgebra.lift]
  all_goals rw [Algebra.smul_def, mul_comm]

variable {B : Type*} [CommRing B] [Algebra ℚ B]

theorem cmTensorEquiv_natural (f : A →ₐ[ℚ] B) (x : CMCocharacterDescent.K ⊗[ℚ] A) :
    cmTensorEquiv B (Algebra.TensorProduct.map (AlgHom.id ℚ CMCocharacterDescent.K) f x) =
      ⟨f (cmTensorEquiv A x).re, f (cmTensorEquiv A x).im⟩ := by
  induction x using TensorProduct.inductionOn with
  | tmul k a => simp [cmTensorEquiv_tmul]
  | add x y hx hy => simp [hx, hy]; rfl

theorem torusMatrix_natural (f : A →ₐ[ℚ] B)
    (t : ModularCurveCMSpecialPair.rationalTorus.Points A) (i j : Fin 2) :
    torusMatrix B (AffineGroupHopf.Points.mapAlg
      ModularCurveCMSpecialPair.rationalTorus f t) i j = f (torusMatrix A t i j) := rfl

/-- The identification commutes with every change of the coefficient algebra. -/
theorem restrictionOfScalarsPointsEquiv_natural (f : A →ₐ[ℚ] B)
    (u : (CMCocharacterDescent.K ⊗[ℚ] A)ˣ) :
    restrictionOfScalarsPointsEquiv B
      (Units.map (Algebra.TensorProduct.map
        (AlgHom.id ℚ CMCocharacterDescent.K) f).toMonoidHom u) =
      AffineGroupHopf.Points.mapAlg ModularCurveCMSpecialPair.rationalTorus f
        (restrictionOfScalarsPointsEquiv A u) := by
  apply torusMatrix_injective B
  apply Units.ext
  ext i j
  rw [torusMatrix_natural]
  have hl := congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M i j)
    (restrictionOfScalarsPointsEquiv_matrix B
      (Units.map (Algebra.TensorProduct.map
        (AlgHom.id ℚ CMCocharacterDescent.K) f).toMonoidHom u))
  have hr := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M i j)
    (restrictionOfScalarsPointsEquiv_matrix A u)
  try dsimp only at hl hr
  rw [hl, hr]
  change quadraticMatrix B (cmTensorEquiv B
    (Algebra.TensorProduct.map (AlgHom.id ℚ CMCocharacterDescent.K) f
      (u : CMCocharacterDescent.K ⊗[ℚ] A))) i j = _
  rw [cmTensorEquiv_natural]
  fin_cases i <;> fin_cases j <;> simp [quadraticMatrix]


end
end VasiuICM.CMRestrictionOfScalars
