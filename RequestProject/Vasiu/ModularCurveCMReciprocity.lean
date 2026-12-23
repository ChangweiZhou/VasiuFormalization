import RequestProject.Vasiu.ModularCurveCMSpecialPair
import RequestProject.Vasiu.ModularCurveSpecialPoints
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# The standard modular CM reciprocity carrier

Va3 §2.7 defines the reciprocity map of a special pair with target
`T(𝔸_f) / closure(T(ℚ))`; §2.8 then uses that map in the Galois action on
special points.  This module constructs that target for the already represented
standard modular CM torus. The construction does not choose a finite-adelic
representative and contains no supplied reciprocity map or canonical-model
conclusion.

The former conditional input supplied a surjective homomorphism whose type did
not identify it with global Artin reciprocity or the reflex norm. That input
and its scheme-side predicate have been removed. Va3 §2.7 uses the convention
that a uniformizer maps to geometric Frobenius. This file now contains only
the actual quotient and the multiplication-side geometry needed by the future
proved reciprocity theorem.
-/

namespace VasiuICM.ModularCurveCMReciprocity

open ModularCurveShimura

/-- Absolute complex automorphisms over the rational modular reflex field. -/
abbrev ComplexGalois := ℂ ≃ₐ[ℚ] ℂ

/-- Matrix realization of represented `GL₂(𝔸_f)`. -/
abbrev FiniteAdelicMatrixGL2 :=
  Matrix.GeneralLinearGroup (Fin 2) FiniteAdeles

/-- Actual finite-adelic points of the constructed rational CM torus. -/
noncomputable abbrev finiteAdelicTorusPoints :=
  (ModularCurveCMSpecialPair.rationalTorus).Points FiniteAdeles

/-- The represented inclusion of the standard CM torus on finite-adelic
points, written in the matrix realization. -/
noncomputable def finiteAdelicTorusToMatrixGL2 :
    finiteAdelicTorusPoints →* FiniteAdelicMatrixGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℚ).toMonoidHom.comp
    (AffineGroupHopf.Hom.pointsMap
      ModularCurveCMSpecialPair.rationalInclusion)

/-- The actual standard CM subgroup of `GL₂(𝔸_f)`. -/
noncomputable def finiteAdelicCMTorus : Subgroup FiniteAdelicMatrixGL2 :=
  Subgroup.map finiteAdelicTorusToMatrixGL2 ⊤

/-- Two invertible matrices of the standard CM shape commute. -/
theorem matrix_mul_comm_of_shape
    (M N : FiniteAdelicMatrixGL2)
    (hM : M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0)
    (hN : N 0 0 = N 1 1 ∧ N 0 1 = -N 1 0) : M * N = N * M := by
  rcases hM with ⟨hMdiag, hMoff⟩
  rcases hN with ⟨hNdiag, hNoff⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i
  · fin_cases j
    · norm_num [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
      rw [hMoff, hNoff]
      ring
    · norm_num [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
      rw [hMdiag, hNdiag]
      ring
  · fin_cases j
    · norm_num [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
      rw [hNdiag, ← hMdiag]
      ring
    · norm_num [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
      rw [hMoff, hNoff]
      ring

/-- The represented finite-adelic CM subgroup is commutative. -/
theorem finiteAdelicCMTorus_mul_comm (x y : finiteAdelicCMTorus) :
    x * y = y * x := by
  obtain ⟨a, -, ha⟩ := x.2
  obtain ⟨b, -, hb⟩ := y.2
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  rw [← ha, ← hb]
  apply matrix_mul_comm_of_shape
  · exact (ComplexMultiplicationTorus.mem_closedSubgroup_points_iff_matrix_shape
      ℚ (AffineGroupHopf.Hom.pointsMap
        ModularCurveCMSpecialPair.rationalInclusion a)).mp ⟨a, rfl⟩
  · exact (ComplexMultiplicationTorus.mem_closedSubgroup_points_iff_matrix_shape
      ℚ (AffineGroupHopf.Hom.pointsMap
        ModularCurveCMSpecialPair.rationalInclusion b)).mp ⟨b, rfl⟩

noncomputable instance : CommGroup finiteAdelicCMTorus :=
  { (inferInstanceAs (Group finiteAdelicCMTorus) : Group finiteAdelicCMTorus) with
    mul_comm := finiteAdelicCMTorus_mul_comm }


/-- Rational points of the constructed standard CM torus. -/
noncomputable abbrev rationalTorusPoints :=
  (ModularCurveCMSpecialPair.rationalTorus).Points ℚ

/-- The diagonal embedding `T(ℚ) → T(𝔸_f)`, followed by the represented
inclusion into the actual finite-adelic CM subgroup. -/
noncomputable def rationalTorusToFiniteAdelicCMTorus :
    rationalTorusPoints →* finiteAdelicCMTorus where
  toFun q := by
    let qf := AffineGroupHopf.Points.mapAlg
      ModularCurveCMSpecialPair.rationalTorus
      (IsScalarTower.toAlgHom ℚ ℚ FiniteAdeles) q
    exact ⟨finiteAdelicTorusToMatrixGL2 qf,
      ⟨qf, Subgroup.mem_top qf, rfl⟩⟩
  map_one' := Subtype.ext (by simp [finiteAdelicTorusToMatrixGL2])
  map_mul' q r := Subtype.ext (by simp [finiteAdelicTorusToMatrixGL2])

/-- The image of the actual rational CM points in the finite-adelic torus. -/
noncomputable def principalRationalCMTorus : Subgroup finiteAdelicCMTorus :=
  Subgroup.map rationalTorusToFiniteAdelicCMTorus ⊤

/-- Va3 §2.7 uses the closure of `T(ℚ)` in `T(𝔸_f)`. -/
noncomputable def reciprocityDenominator : Subgroup finiteAdelicCMTorus :=
  principalRationalCMTorus.topologicalClosure

/-- The actual target `T(𝔸_f) / closure(T(ℚ))` of the standard CM
reciprocity map. -/
noncomputable abbrev ReciprocityTarget :=
  finiteAdelicCMTorus ⧸ reciprocityDenominator

/-- Automorphisms of `ℂ` over `ℚ(i)`, represented inside the already used
`Aut_ℚ(ℂ)`.  Restriction to the maximal abelian algebraic extension is the
domain of the reciprocity map in Va3 §2.7. -/
def standardCMGalois : Subgroup ComplexGalois where
  carrier := {σ | σ Complex.I = Complex.I}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ
    change σ (τ Complex.I) = Complex.I
    rw [hτ, hσ]
  inv_mem' := by
    intro σ hσ
    change σ⁻¹ Complex.I = Complex.I
    apply σ.injective
    simpa using! hσ.symm

/-- Forget the proved CM-shape membership and return the corresponding
represented `GL₂(𝔸_f)` point. -/
noncomputable def finiteAdelicCMTorusToGL2 :
    finiteAdelicCMTorus →* FiniteAdelicGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℚ).symm.toMonoidHom.comp finiteAdelicCMTorus.subtype

/-- The standard CM point with arbitrary finite-adelic coordinate on the full
modular tower.  Keeping the coordinate explicit is essential: reciprocity
multiplies it on the left, whereas Hecke correspondences multiply it on the
right. -/
noncomputable def standardCMTowerPointAt (a : FiniteAdelicGL2) :
    ComplexShimuraTowerPoints :=
  Quotient.mk ModularCurveShimura.fullComplexUniformizationSetoid
    (⟨ModularCurveShimura.hImaginaryMatrix,
        ModularCurveShimura.hImaginaryMatrix_mem_hodgeConjugacyClass⟩, a)

@[simp] theorem standardCMTowerPointAt_one :
    standardCMTowerPointAt 1 = ModularCurveShimura.standardSpecialTowerPoint := rfl

/-- The standard CM point with arbitrary finite-adelic coordinate at level
`K`. -/
noncomputable def standardCMPointAt
    (K : Subgroup FiniteAdelicGL2) (a : FiniteAdelicGL2) :
    ComplexShimuraPoints K :=
  towerToLevel K (standardCMTowerPointAt a)

@[simp] theorem standardCMPointAt_one (K : Subgroup FiniteAdelicGL2) :
    standardCMPointAt K 1 = ModularCurveShimura.standardSpecialPoint K := rfl

/-- Right Hecke translation remains on the right of the arbitrary adelic
coordinate. -/
theorem towerRightTranslate_standardCMTowerPointAt
    (a g : FiniteAdelicGL2) :
    towerRightTranslate g (standardCMTowerPointAt a) =
      standardCMTowerPointAt (a * g) := rfl

/-- A left reciprocity factor commutes with subsequent right Hecke
translation.  This is the exact multiplication-side square required by the
double-quotient convention; it is not an Artin reciprocity theorem. -/
theorem leftReciprocity_rightHecke
    (r a g : FiniteAdelicGL2) :
    towerRightTranslate g (standardCMTowerPointAt (r * a)) =
      standardCMTowerPointAt (r * (a * g)) := by
  rw [towerRightTranslate_standardCMTowerPointAt, mul_assoc]

end VasiuICM.ModularCurveCMReciprocity
