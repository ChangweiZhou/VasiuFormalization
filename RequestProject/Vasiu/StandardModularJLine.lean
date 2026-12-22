import Mathlib.Analysis.Complex.Polynomial.Basic
import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ

/-!
# The rational affine j-line

This module constructs the explicit scheme candidate underlying the
level-one modular canonical model: the affine line over `Q`.  Its complex
points over `Spec Q` are identified with `C` by the affine coordinate, and
that identification is equivariant for the actual action of `Aut_Q(C)`.

Mathlib's existence theorem for elliptic curves with prescribed `j`, together
with its same-`j` variable-change theorem over separably closed fields, then
identifies these points with variable-change classes of actual complex
elliptic Weierstrass models.

This is not yet the canonical-model theorem. Gate 3C still requires the
classical analytic `j`-uniformization identifying the actual adelic modular
double quotient with these complex points, its Hecke compatibility,
special-pair reciprocity, and the corresponding uniqueness statement.
-/

namespace VasiuICM.StandardModularJLine

open CategoryTheory AlgebraicGeometry
open CanonicalShimuraModel

/-- The actual affine `j`-line over the modular reflex field `Q`. -/
noncomputable def jLine : RationalScheme :=
  Over.mk (𝔸(Fin 1; Spec (CommRingCat.of ℚ)) ↘ Spec (CommRingCat.of ℚ))

/-- Complex points of the rational `j`-line are its single global affine
coordinate on `Spec C`. -/
noncomputable def rationalComplexPointsEquivSections :
    RationalComplexPoints jLine ≃
      (Fin 1 → Γ(Spec (CommRingCat.of ℂ), ⊤)) where
  toFun f := fun i =>
    f.1.appTop (AffineSpace.coord (Spec (CommRingCat.of ℚ)) i)
  invFun v :=
    ⟨AffineSpace.homOfVector complexToRationalBase v,
      AffineSpace.homOfVector_over complexToRationalBase v⟩
  left_inv f := by
    apply Subtype.ext
    apply AffineSpace.hom_ext
    · simpa only [AffineSpace.homOfVector_over] using! f.2.symm
    · intro i
      exact AffineSpace.homOfVector_appTop_coord
        complexToRationalBase
        (fun j => f.1.appTop (AffineSpace.coord (Spec (CommRingCat.of ℚ)) j)) i
  right_inv v := by
    funext i
    exact AffineSpace.homOfVector_appTop_coord complexToRationalBase v i

/-- Evaluation at the unique affine coordinate identifies the complex points
of the rational `j`-line with `C`. -/
noncomputable def complexPointsEquiv : RationalComplexPoints jLine ≃ ℂ :=
  rationalComplexPointsEquivSections.trans
    ((Equiv.funUnique (Fin 1) Γ(Spec (CommRingCat.of ℂ), ⊤)).trans
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toEquiv)

/-- The affine coordinate is compatible with the rational descent action:
the scheme-theoretic action of `Aut_Q(C)` becomes its usual action on `C`. -/
theorem complexPointsEquiv_galois
    (σ : ComplexGalois) (x : RationalComplexPoints jLine) :
    complexPointsEquiv (σ • x) = σ (complexPointsEquiv x) := by
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.1).appTop
        (AffineSpace.coord (Spec (CommRingCat.of ℚ)) 0)) =
    σ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (x.1.appTop (AffineSpace.coord (Spec (CommRingCat.of ℚ)) 0)))
  rw [Scheme.Hom.comp_appTop]
  change ((x.1.appTop ≫
      (Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
        (AffineSpace.coord (Spec (CommRingCat.of ℚ)) 0)) = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

/-! ## Algebraic coarse moduli over C -/

/-- Actual elliptic Weierstrass models over `C`. -/
abbrev ComplexEllipticModel :=
  {E : WeierstrassCurve ℂ // E.IsElliptic}

/-- Two complex elliptic models represent the same elliptic curve when an
actual Weierstrass variable change carries one to the other. -/
def IsomorphicComplexEllipticModel
    (E E' : ComplexEllipticModel) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange ℂ, C • E.1 = E'.1

theorem isomorphicComplexEllipticModel_refl
    (E : ComplexEllipticModel) : IsomorphicComplexEllipticModel E E := by
  exact ⟨1, one_smul _ _⟩

theorem isomorphicComplexEllipticModel_symm
    {E E' : ComplexEllipticModel}
    (h : IsomorphicComplexEllipticModel E E') :
    IsomorphicComplexEllipticModel E' E := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C⁻¹, ?_⟩
  rw [← hC, ← mul_smul, inv_mul_cancel, one_smul]

theorem isomorphicComplexEllipticModel_trans
    {E E' E'' : ComplexEllipticModel}
    (h : IsomorphicComplexEllipticModel E E')
    (h' : IsomorphicComplexEllipticModel E' E'') :
    IsomorphicComplexEllipticModel E E'' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C' * C, ?_⟩
  rw [mul_smul, hC, hC']

/-- The variable-change equivalence relation on complex elliptic models. -/
def complexEllipticModelSetoid : Setoid ComplexEllipticModel where
  r := IsomorphicComplexEllipticModel
  iseqv := ⟨isomorphicComplexEllipticModel_refl,
    @isomorphicComplexEllipticModel_symm,
    @isomorphicComplexEllipticModel_trans⟩

/-- Variable-change classes of actual elliptic Weierstrass models over `C`. -/
abbrev ComplexEllipticModuli := Quotient complexEllipticModelSetoid

/-- The `j`-invariant descends to variable-change classes. -/
noncomputable def moduliJInvariant : ComplexEllipticModuli → ℂ :=
  Quotient.lift (fun E : ComplexEllipticModel =>
    letI : E.1.IsElliptic := E.2
    E.1.j) (by
    intro E E' h
    obtain ⟨C, hC⟩ := h
    letI : E.1.IsElliptic := E.2
    let EC : ComplexEllipticModel := ⟨C • E.1, inferInstance⟩
    have hEC : EC = E' := Subtype.ext hC
    subst E'
    change E.1.j = (C • E.1).j
    exact (WeierstrassCurve.variableChange_j (W := E.1) (C := C)).symm)

/-- Every complex number is the `j`-invariant of an actual elliptic model. -/
theorem moduliJInvariant_surjective :
    Function.Surjective moduliJInvariant := by
  intro j
  let E : ComplexEllipticModel :=
    ⟨WeierstrassCurve.ofJ j, inferInstance⟩
  refine ⟨Quotient.mk complexEllipticModelSetoid E, ?_⟩
  change (WeierstrassCurve.ofJ j).j = j
  exact WeierstrassCurve.ofJ_j j

/-- Over the separably closed field `C`, equal `j`-invariants give an actual
variable change, so `j` separates the moduli classes. -/
theorem moduliJInvariant_injective :
    Function.Injective moduliJInvariant := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ E =>
      induction y using Quotient.inductionOn with
      | _ E' =>
          intro h
          apply Quotient.sound
          letI : E.1.IsElliptic := E.2
          letI : E'.1.IsElliptic := E'.2
          change E.1.j = E'.1.j at h
          exact WeierstrassCurve.exists_variableChange_of_j_eq E.1 E'.1 h

/-- Complex elliptic moduli classes are classified exactly by `j`. -/
noncomputable def complexEllipticModuliEquiv :
    ComplexEllipticModuli ≃ ℂ :=
  Equiv.ofBijective moduliJInvariant
    ⟨moduliJInvariant_injective, moduliJInvariant_surjective⟩

/-- The complex points of the rational `j`-line are the variable-change
classes of actual complex elliptic models. -/
noncomputable def complexPointsEquivModuli :
    RationalComplexPoints jLine ≃ ComplexEllipticModuli :=
  complexPointsEquiv.trans complexEllipticModuliEquiv.symm

end VasiuICM.StandardModularJLine
