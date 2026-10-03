import RequestProject.Concrete.AffineGroupRealConjugation
import RequestProject.Vasiu.ModularCurveConjugacyClass

/-!
# Determination inside the conjugacy orbit of the exact standard Hodge morphism

Over every real algebra the exact fixed h has the matrix a I + b h(i).
Consequently its real conjugates with the same value at i agree as represented
morphisms. This assertion is restricted to the orbit of this exact h; it is
false for arbitrary Deligne-torus homomorphisms with additional norm characters.
The production-domain and canonical-scheme comparisons remain separate.
-/

noncomputable section
namespace VasiuICM.ModularCurveShimura

open scoped TensorProduct
open AffineGroupHopf

/-- The exact direct real-matrix realization of the fixed Deligne inclusion. -/
def hPointMatrix {A : Type*} [CommRing A] [Algebra ℝ A]
    (s : DeligneTorus.affineGroup.Points A) : Matrix.GeneralLinearGroup (Fin 2) A :=
  GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ
    (Hom.pointsMap DeligneTorus.inclusion s)

/-- This direct matrix is tied to the exact existing rational-base-change h. -/
theorem hPointMatrix_entry {A : Type*} [CommRing A] [Algebra ℝ A]
    (s : DeligneTorus.affineGroup.Points A) (i j : Fin 2) :
    hPointMatrix s i j = (Hom.pointsMap h s)
      ((1 : ℝ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ i j) := by
  rw [Hom.pointsMap_apply, h_tmul_entry]
  rfl

/-- The fixed linear formula holds on every commutative real algebra,
including nonreduced algebras. -/
theorem hPointMatrix_formula {A : Type*} [CommRing A] [Algebra ℝ A]
    (s : DeligneTorus.affineGroup.Points A) :
    (hPointMatrix s : Matrix (Fin 2) (Fin 2) A) =
      hPointMatrix s 0 0 • (1 : Matrix (Fin 2) (Fin 2) A) +
      hPointMatrix s 1 0 •
        (Matrix.GeneralLinearGroup.map (algebraMap ℝ A) hImaginaryMatrix :
          Matrix (Fin 2) (Fin 2) A) := by
  have hs : Hom.pointsMap DeligneTorus.inclusion s ∈ DeligneTorus.closedSubgroup.points A :=
    ⟨s, rfl⟩
  obtain ⟨hd, ho⟩ :=
    (DeligneTorus.mem_closedSubgroup_points_iff_matrix_shape _).mp hs
  change hPointMatrix s 0 0 = hPointMatrix s 1 1 at hd
  change hPointMatrix s 0 1 = -hPointMatrix s 1 0 at ho
  rw [hImaginaryMatrix_eq_complexMultiplication]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [complexUnitsToGL2, complexImaginaryUnit, complexMultiplicationMatrix, hd, ho]

private theorem conjugate_linear_matrix {A : Type*} [CommRing A]
    (g : Matrix.GeneralLinearGroup (Fin 2) A) (J : Matrix (Fin 2) (Fin 2) A)
    (a b : A) :
    (g : Matrix (Fin 2) (Fin 2) A) * (a • 1 + b • J) *
        (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) =
      a • (1 : Matrix (Fin 2) (Fin 2) A) +
        b • ((g : Matrix (Fin 2) (Fin 2) A) * J *
          (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A)) := by
  have hg : (g : Matrix (Fin 2) (Fin 2) A) *
      (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) = (1 : Matrix (Fin 2) (Fin 2) A) :=
    congrArg (fun q : Matrix.GeneralLinearGroup (Fin 2) A => q.val) (mul_inv_cancel g)
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hg]

/-- Equality at i determines all algebra-valued points only within the
conjugacy orbit of the exact fixed linear Hodge morphism. -/
theorem conjugate_hPointMatrix_eq_of_hImaginary_eq {g g' : RealGL2}
    (hJ : g * hImaginaryMatrix * g⁻¹ = g' * hImaginaryMatrix * g'⁻¹)
    {A : Type*} [CommRing A] [Algebra ℝ A] (s : DeligneTorus.affineGroup.Points A) :
    Matrix.GeneralLinearGroup.map (algebraMap ℝ A) g * hPointMatrix s *
        (Matrix.GeneralLinearGroup.map (algebraMap ℝ A) g)⁻¹ =
      Matrix.GeneralLinearGroup.map (algebraMap ℝ A) g' * hPointMatrix s *
        (Matrix.GeneralLinearGroup.map (algebraMap ℝ A) g')⁻¹ := by
  let F := Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℝ A)
  have he := congrArg F hJ
  simp only [map_mul, map_inv] at he
  have hm : (F g : Matrix (Fin 2) (Fin 2) A) *
      (F hImaginaryMatrix : Matrix (Fin 2) (Fin 2) A) *
        ((F g)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) =
    (F g' : Matrix (Fin 2) (Fin 2) A) *
      (F hImaginaryMatrix : Matrix (Fin 2) (Fin 2) A) *
        ((F g')⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) :=
    congrArg (fun q : Matrix.GeneralLinearGroup (Fin 2) A => q.val) he
  apply Units.ext
  change (F g : Matrix (Fin 2) (Fin 2) A) * (hPointMatrix s : Matrix (Fin 2) (Fin 2) A) *
      ((F g)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) =
    (F g' : Matrix (Fin 2) (Fin 2) A) * (hPointMatrix s : Matrix (Fin 2) (Fin 2) A) *
      ((F g')⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A)
  rw [hPointMatrix_formula, conjugate_linear_matrix, conjugate_linear_matrix]
  rw [hm]

private theorem gl2PointsEquiv_mapAlg {A B : Type*}
    [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (α : A →ₐ[ℝ] B) (p : DeligneTorus.ambientGroup.Points A) :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ
        (Points.mapAlg DeligneTorus.ambientGroup α p) =
      Matrix.GeneralLinearGroup.map α.toRingHom
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ p) :=
  GeneralLinearCoordinate.matrixUnitOfPoint_comp (Fin 2) ℝ α (Points.toAlgHom p)

def realMatrixPoint (g : RealGL2) : DeligneTorus.ambientGroup.Points ℝ :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ).symm g

/-- The all-real-algebra matrix argument yields equality of actual represented
conjugates of the fixed Deligne inclusion. -/
theorem realConjugate_inclusion_eq_of_hImaginary_eq {g g' : RealGL2}
    (hJ : g * hImaginaryMatrix * g⁻¹ = g' * hImaginaryMatrix * g'⁻¹) :
    Hom.realConjugate (realMatrixPoint g) DeligneTorus.inclusion =
      Hom.realConjugate (realMatrixPoint g') DeligneTorus.inclusion := by
  apply Hom.ext_of_pointsMap_universal
  rw [Hom.realConjugate_pointsMap, Hom.realConjugate_pointsMap]
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ).injective
  simp only [map_mul, map_inv, gl2PointsEquiv_mapAlg,
    realMatrixPoint, MulEquiv.apply_symm_apply]
  exact conjugate_hPointMatrix_eq_of_hImaginary_eq hJ
    (Points.ofAlgHom (AlgHom.id ℝ DeligneTorus.affineGroup.Coord))

private theorem real_pointsMap_mapAlg {S T : AffineGroupHopf.{0, 0} ℝ}
    (f : AffineGroupHopf.Hom S T) {A B : Type*}
    [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (α : A →ₐ[ℝ] B) (s : S.Points A) :
    Hom.pointsMap f (Points.mapAlg S α s) =
      Points.mapAlg T α (Hom.pointsMap f s) := rfl

private theorem realConjugate_comp_target {S T U : AffineGroupHopf.{0, 0} ℝ}
    (φ : AffineGroupHopf.Hom T U) (t : T.Points ℝ) (f : AffineGroupHopf.Hom S T) :
    Hom.realConjugate (Hom.pointsMap φ t) (Hom.comp φ f) =
      Hom.comp φ (Hom.realConjugate t f) := by
  apply Hom.ext_of_pointsMap_universal
  simp only [Hom.realConjugate_pointsMap, Hom.pointsMap_comp,
    map_mul, map_inv, real_pointsMap_mapAlg]

/-- The real conjugating point in the exact rational group's real base change. -/
def realCoverPoint (g : RealGL2) : realBaseChange.Points ℝ :=
  Hom.pointsMap realLinearToBaseChange (realMatrixPoint g)

/-- Only within the orbit of the exact existing h, equality at i determines
the full represented Hodge morphism. No assertion is made for arbitrary h. -/
theorem realConjugate_h_eq_of_hImaginary_eq {g g' : RealGL2}
    (hJ : g * hImaginaryMatrix * g⁻¹ = g' * hImaginaryMatrix * g'⁻¹) :
    Hom.realConjugate (realCoverPoint g) h =
      Hom.realConjugate (realCoverPoint g') h := by
  change Hom.realConjugate (Hom.pointsMap realLinearToBaseChange (realMatrixPoint g))
      (Hom.comp realLinearToBaseChange DeligneTorus.inclusion) =
    Hom.realConjugate (Hom.pointsMap realLinearToBaseChange (realMatrixPoint g'))
      (Hom.comp realLinearToBaseChange DeligneTorus.inclusion)
  rw [realConjugate_comp_target, realConjugate_comp_target,
    realConjugate_inclusion_eq_of_hImaginary_eq hJ]

end VasiuICM.ModularCurveShimura

#print axioms VasiuICM.ModularCurveShimura.hPointMatrix_formula
#print axioms VasiuICM.ModularCurveShimura.conjugate_hPointMatrix_eq_of_hImaginary_eq
#print axioms VasiuICM.ModularCurveShimura.realConjugate_h_eq_of_hImaginary_eq
