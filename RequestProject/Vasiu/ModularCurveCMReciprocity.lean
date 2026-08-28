import RequestProject.Vasiu.ModularCurveCMSpecialPair
import RequestProject.Vasiu.ModularCurveSpecialPoints
import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization

/-!
# The standard modular CM reciprocity carrier

Va3 §2.7 defines the reciprocity map of a special pair with target
`T(𝔸_f) / closure(T(ℚ))`; §2.8 then uses that map in the Galois action on
special points.  This module constructs that target for the already represented
standard modular CM torus.  In particular, the source input below does not
choose a finite-adelic representative and does not contain a scheme, canonical
model, integral model, or transfer conclusion.

The one retained classical input is the exact standard-special-pair instance
of global Artin reciprocity, with the convention in Va3 §2.7 that a
uniformizer maps to geometric Frobenius.  Its source is Va3 §2.7, which in
turn invokes global class field theory.  The canonical-model equation remains
a separate predicate.
-/

namespace VasiuICM.ModularCurveCMReciprocity

open ModularCurveShimura CanonicalShimuraModel
open CategoryTheory AlgebraicGeometry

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
  { inferInstanceAs (Group finiteAdelicCMTorus) with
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
    simpa using hσ.symm

/-- **Narrow B_SRC input: Va3 §2.7, standard modular CM special pair.**

This is the global-Artin reciprocity homomorphism after restriction from
`Aut(ℂ/ℚ(i))` to the maximal abelian algebraic extension and after the
constructed cocharacter/norm map of the represented standard special pair.
The target is fixed above; callers do not choose a torus, quotient, or target
group.  Surjectivity records the class-field-theoretic reciprocity theorem and
rules out an arbitrary trivial homomorphism. -/
structure Va3Section27StandardCMReciprocity where
  reciprocity : standardCMGalois →* ReciprocityTarget
  surjective : Function.Surjective reciprocity

/-- A chosen finite-adelic torus representative of the source-defined
reciprocity class.  This choice is made internally from the actual quotient. -/
noncomputable def reciprocityRepresentative
    (R : Va3Section27StandardCMReciprocity) (σ : standardCMGalois) :
    finiteAdelicCMTorus :=
  Classical.choose
    (QuotientGroup.mk'_surjective reciprocityDenominator (R.reciprocity σ))

theorem reciprocityRepresentative_class
    (R : Va3Section27StandardCMReciprocity) (σ : standardCMGalois) :
    QuotientGroup.mk' reciprocityDenominator (reciprocityRepresentative R σ) =
      R.reciprocity σ :=
  Classical.choose_spec
    (QuotientGroup.mk'_surjective reciprocityDenominator (R.reciprocity σ))

/-- Forget the proved CM-shape membership and return the corresponding
represented `GL₂(𝔸_f)` point. -/
noncomputable def finiteAdelicCMTorusToGL2 :
    finiteAdelicCMTorus →* FiniteAdelicGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℚ).symm.toMonoidHom.comp finiteAdelicCMTorus.subtype

/-- The exact standard-special-point reciprocity equation at a finite level.
It is intentionally separate from the §2.7 source input: this predicate has a
scheme and a Galois action, while the source input above does not. -/
def SatisfiesStandardCMReciprocity
    (K : Subgroup FiniteAdelicGL2)
    (X : RationalScheme) (U : ComplexUniformization K X)
    (R : Va3Section27StandardCMReciprocity) : Prop :=
  ∀ σ : standardCMGalois,
    σ.1 • U.equiv (ModularCurveShimura.standardSpecialPoint K) =
      U.equiv (towerToLevel K
        (towerRightTranslate
          (finiteAdelicCMTorusToGL2 (reciprocityRepresentative R σ))
          ModularCurveShimura.standardSpecialTowerPoint))

/-- The standard-pair reciprocity condition is invariant under an actual
isomorphism of models over `Spec ℚ`.  This is the transport statement needed
before the standard clause can be included in the source-faithful canonical-
model predicate; it does not assert canonicality from the standard point
alone. -/
theorem SatisfiesStandardCMReciprocity.of_iso
    {K : Subgroup FiniteAdelicGL2}
    {X Y : RationalScheme}
    (U : ComplexUniformization K X)
    (R : Va3Section27StandardCMReciprocity)
    (hR : SatisfiesStandardCMReciprocity K X U R)
    (e : X.left ≅ Y.left) (he : e.hom ≫ Y.hom = X.hom) :
    SatisfiesStandardCMReciprocity K Y (U.of_iso e he) R := by
  intro σ
  change rationalComplexPointsEquiv e he
      (σ.1 • U.equiv (standardSpecialPoint K)) =
    rationalComplexPointsEquiv e he
      (U.equiv (towerToLevel K
        (towerRightTranslate
          (finiteAdelicCMTorusToGL2 (reciprocityRepresentative R σ))
          standardSpecialTowerPoint)))
  rw [rationalComplexPointsEquiv_equivariant]
  exact congrArg (rationalComplexPointsEquiv e he) (hR σ)

end VasiuICM.ModularCurveCMReciprocity
