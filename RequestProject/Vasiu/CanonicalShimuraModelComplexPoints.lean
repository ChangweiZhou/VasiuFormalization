import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Comma.Over.Basic
import RequestProject.Vasiu.ModularCurveComplexUniformization

/-!
# Complex points and rational descent for canonical Shimura models

This module supplies the scheme side of the R1D canonical-model predicate.
For an actual scheme over `ℚ`, it constructs the genuine action of
`Aut_ℚ(ℂ)` on its complex points over `Spec ℚ`, proves functoriality, and
defines the modular complex-uniformization datum against the actual adelic
double quotient.

The reciprocity law for special points is deliberately not asserted here.
Complex uniformization is necessary for a canonical model but does not by
itself characterize the canonical descent.
-/

namespace VasiuICM
namespace CanonicalShimuraModel

open CategoryTheory AlgebraicGeometry

/-- The absolute complex Galois group over the modular reflex field `ℚ`. -/
abbrev ComplexGalois := ℂ ≃ₐ[ℚ] ℂ

/-- Complex-valued points of an actual scheme. -/
abbrev ComplexPoints (X : Scheme) := Spec (CommRingCat.of ℂ) ⟶ X

/-- The left Galois action on complex points. Contravariance of `Spec` means
that precomposition by `Spec(σ)` has the correct left action law. -/
noncomputable instance complexPointsMulAction (X : Scheme) :
    MulAction ComplexGalois (ComplexPoints X) where
  smul σ x := Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x
  one_smul x := by
    change Spec.map (CommRingCat.ofHom (1 : ComplexGalois).toRingHom) ≫ x = x
    rw [show CommRingCat.ofHom (1 : ComplexGalois).toRingHom =
      𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id, Category.id_comp]
  mul_smul σ τ x := by
    change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) ≫ x =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2

/-- A scheme morphism induces the covariant map on complex points. -/
noncomputable def complexPointsMap {X Y : Scheme} (f : X ⟶ Y) :
    ComplexPoints X → ComplexPoints Y := fun x => x ≫ f

/-- Maps of schemes commute with the actual complex Galois action. -/
theorem complexPointsMap_equivariant {X Y : Scheme} (f : X ⟶ Y)
    (σ : ComplexGalois) (x : ComplexPoints X) :
    complexPointsMap f (σ • x) = σ • complexPointsMap f x := by
  simp only [complexPointsMap, complexPointsMulAction]
  rfl

/-- A scheme isomorphism induces an equivalence of complex-point sets. -/
noncomputable def complexPointsEquiv {X Y : Scheme} (e : X ≅ Y) :
    ComplexPoints X ≃ ComplexPoints Y where
  toFun x := x ≫ e.hom
  invFun y := y ≫ e.inv
  left_inv x := by simp
  right_inv y := by simp

theorem complexPointsEquiv_equivariant {X Y : Scheme} (e : X ≅ Y)
    (σ : ComplexGalois) (x : ComplexPoints X) :
    complexPointsEquiv e (σ • x) = σ • complexPointsEquiv e x := by
  exact complexPointsMap_equivariant e.hom σ x

/-- An actual scheme over the modular reflex field `ℚ`. -/
abbrev RationalScheme := Over (Spec (CommRingCat.of ℚ))

/-- The canonical geometric-point base map `Spec ℂ → Spec ℚ`. -/
noncomputable def complexToRationalBase :
    Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))

/-- Complex points of a rational scheme whose structure triangle is the
canonical one over `Spec ℚ`. -/
def RationalComplexPoints (X : RationalScheme) :=
  {x : ComplexPoints X.left // x ≫ X.hom = complexToRationalBase}

/-- A `ℚ`-automorphism of `ℂ` preserves the structure triangle of a complex
point over `Spec ℚ`. -/
theorem galois_smul_over {X : RationalScheme} (σ : ComplexGalois)
    (x : RationalComplexPoints X) :
    (σ • x.1) ≫ X.hom = complexToRationalBase := by
  change (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.1) ≫ X.hom = _
  rw [Category.assoc, x.2]
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) = _
  rw [← Spec.map_comp]
  congr 1
  ext q
  exact σ.commutes q

/-- The actual Galois action restricted to complex points over `Spec ℚ`. -/
noncomputable instance rationalComplexPointsMulAction (X : RationalScheme) :
    MulAction ComplexGalois (RationalComplexPoints X) where
  smul σ x := ⟨σ • x.1, galois_smul_over σ x⟩
  one_smul x := Subtype.ext (one_smul ComplexGalois x.1)
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ x.1)

/-- An isomorphism of rational schemes transports their complex points over
the base. -/
noncomputable def rationalComplexPointsEquiv {X Y : RationalScheme}
    (e : X.left ≅ Y.left) (he : e.hom ≫ Y.hom = X.hom) :
    RationalComplexPoints X ≃ RationalComplexPoints Y where
  toFun x := ⟨x.1 ≫ e.hom, by rw [Category.assoc, he, x.2]⟩
  invFun y := ⟨y.1 ≫ e.inv, by
    have hinv : e.inv ≫ X.hom = Y.hom := by
      calc
        e.inv ≫ X.hom = e.inv ≫ (e.hom ≫ Y.hom) := by rw [he]
        _ = Y.hom := e.inv_hom_id_assoc Y.hom
    rw [Category.assoc, hinv, y.2]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

theorem rationalComplexPointsEquiv_equivariant {X Y : RationalScheme}
    (e : X.left ≅ Y.left) (he : e.hom ≫ Y.hom = X.hom)
    (σ : ComplexGalois) (x : RationalComplexPoints X) :
    rationalComplexPointsEquiv e he (σ • x) =
      σ • rationalComplexPointsEquiv e he x := by
  apply Subtype.ext
  exact complexPointsMap_equivariant e.hom σ x.1

/-- A rational scheme has the required modular complex realization at level
`K` when its complex points over `ℚ` are identified with the actual double
quotient. This is a prerequisite of canonicity, not the reciprocity
condition. -/
structure ComplexUniformization
    (K : Subgroup ModularCurveShimura.FiniteAdelicGL2)
    (X : RationalScheme) where
  equiv : ModularCurveShimura.ComplexShimuraPoints K ≃ RationalComplexPoints X

/-- The algebraic Galois action on a rational model's complex points induces
an action on the exact adelic double quotient through its complex
uniformization.  Thus the Galois action used by canonical-model reciprocity is
not extra caller-selected data: it is determined by the rational scheme and
its uniformization. -/
noncomputable def ComplexUniformization.galoisAction
    {K : Subgroup ModularCurveShimura.FiniteAdelicGL2}
    {X : RationalScheme} (U : ComplexUniformization K X) :
    MulAction ComplexGalois (ModularCurveShimura.ComplexShimuraPoints K) where
  smul σ z := U.equiv.symm (σ • U.equiv z)
  one_smul z := by
    change U.equiv.symm (1 • U.equiv z) = z
    rw [one_smul, U.equiv.symm_apply_apply]
  mul_smul σ τ z := by
    change U.equiv.symm ((σ * τ) • U.equiv z) =
      U.equiv.symm (σ • U.equiv (U.equiv.symm (τ • U.equiv z)))
    rw [U.equiv.apply_symm_apply, mul_smul]

/-- The complex-uniformization equivalence is equivariant for the induced
double-quotient Galois action and the actual algebraic Galois action on the
rational scheme. -/
theorem ComplexUniformization.equiv_galoisAction
    {K : Subgroup ModularCurveShimura.FiniteAdelicGL2}
    {X : RationalScheme} (U : ComplexUniformization K X)
    (σ : ComplexGalois) (z : ModularCurveShimura.ComplexShimuraPoints K) :
    U.equiv ((U.galoisAction).smul σ z) = σ • U.equiv z := by
  change U.equiv (U.equiv.symm (σ • U.equiv z)) = _
  rw [U.equiv.apply_symm_apply]

/-- Complex uniformization is invariant under isomorphism over `Spec ℚ`. -/
noncomputable def ComplexUniformization.of_iso
    {K : Subgroup ModularCurveShimura.FiniteAdelicGL2}
    {X Y : RationalScheme} (U : ComplexUniformization K X)
    (e : X.left ≅ Y.left) (he : e.hom ≫ Y.hom = X.hom) :
    ComplexUniformization K Y where
  equiv := U.equiv.trans (rationalComplexPointsEquiv e he)

end CanonicalShimuraModel
end VasiuICM
