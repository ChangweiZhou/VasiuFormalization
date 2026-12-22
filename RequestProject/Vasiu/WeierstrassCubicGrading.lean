import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!+# The actual homogeneous Weierstrass cubic

The grading is constructed on the quotient by the displayed homogeneous cubic.
No geometric property or comparison is supplied as data. The intended concrete
consumer is the integral universal equation in `StandardModularIntegralUniversalCurve`.
The degree-zero base and affine-chart comparisons are subsequent obligations.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial DirectSum
open AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev PolynomialRing := MvPolynomial (Fin 3) A

theorem cubic_homogeneous : W.toProjective.polynomial.IsHomogeneous 3 := by
  have hx (i : Fin 3) := MvPolynomial.isHomogeneous_X A i
  have h1 : ((X (1 : Fin 3) : PolynomialRing (A := A)) ^ 2 * X 2).IsHomogeneous 3 := by
    simpa using! (hx 1).pow 2 |>.mul (hx 2)
  have h2 : (C W.a₁ * X 0 * X 1 * X 2 : PolynomialRing (A := A)).IsHomogeneous 3 := by
    simpa [mul_assoc] using! (((hx 0).mul (hx 1)).mul (hx 2)).C_mul W.a₁
  have h3 : (C W.a₃ * X 1 * X 2 ^ 2 : PolynomialRing (A := A)).IsHomogeneous 3 := by
    simpa [mul_assoc] using! ((hx 1).mul ((hx 2).pow 2)).C_mul W.a₃
  have h4 : (X (0 : Fin 3) ^ 3 : PolynomialRing (A := A)).IsHomogeneous 3 := by
    simpa using! (hx 0).pow 3
  have h5 : (C W.a₂ * X 0 ^ 2 * X 2 : PolynomialRing (A := A)).IsHomogeneous 3 := by
    simpa [mul_assoc] using! (((hx 0).pow 2).mul (hx 2)).C_mul W.a₂
  have h6 : (C W.a₄ * X 0 * X 2 ^ 2 : PolynomialRing (A := A)).IsHomogeneous 3 := by
    simpa [mul_assoc] using! ((hx 0).mul ((hx 2).pow 2)).C_mul W.a₄
  have h7 : (C W.a₆ * X 2 ^ 3 : PolynomialRing (A := A)).IsHomogeneous 3 := by
    simpa using! ((hx 2).pow 3).C_mul W.a₆
  exact ((h1.add h2).add h3).sub (((h4.add h5).add h6).add h7)

def cubicIdeal : Ideal (PolynomialRing (A := A)) :=
  Ideal.span {W.toProjective.polynomial}

theorem cubicIdeal_homogeneous :
    (cubicIdeal W).IsHomogeneous (homogeneousSubmodule (Fin 3) A) := by
  apply Ideal.homogeneous_span
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact ⟨3, cubic_homogeneous W⟩

abbrev CoordinateRing := PolynomialRing (A := A) ⧸ cubicIdeal W

def quotientMap : PolynomialRing (A := A) →ₐ[A] CoordinateRing W :=
  Ideal.Quotient.mkₐ A (cubicIdeal W)

def degree (n : ℕ) : Submodule A (CoordinateRing W) :=
  (homogeneousSubmodule (Fin 3) A n).map (quotientMap W).toLinearMap

private def quotientPiece (n : ℕ) :
    homogeneousSubmodule (Fin 3) A n →+ degree W n where
  toFun x := ⟨quotientMap W x, Submodule.mem_map.mpr ⟨x, x.property, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private def quotientSum : PolynomialRing (A := A) →+ ⨁ n, degree W n :=
  (DirectSum.map (quotientPiece W)).comp
    (DirectSum.decomposeAddEquiv (homogeneousSubmodule (Fin 3) A)).toAddMonoidHom

private theorem quotientSum_eq_zero {p : PolynomialRing (A := A)}
    (hp : p ∈ cubicIdeal W) : quotientSum W p = 0 := by
  apply DirectSum.ext
  intro n
  apply Subtype.ext
  change quotientMap W (DirectSum.decompose (homogeneousSubmodule (Fin 3) A) p n) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (cubicIdeal_homogeneous W n hp)

private def quotientDecompose : CoordinateRing W →+ ⨁ n, degree W n :=
  QuotientAddGroup.lift (cubicIdeal W).toAddSubgroup (quotientSum W)
    (fun _ hp => quotientSum_eq_zero W hp)

private theorem quotientDecompose_mk (p : PolynomialRing (A := A)) :
    quotientDecompose W (quotientMap W p) = quotientSum W p := rfl

private theorem recompose_quotientSum (p : PolynomialRing (A := A)) :
    DirectSum.coeAddMonoidHom (degree W) (quotientSum W p) = quotientMap W p := by
  have h : (DirectSum.coeAddMonoidHom (degree W)).comp (DirectSum.map (quotientPiece W)) =
      (quotientMap W).toAddMonoidHom.comp
        (DirectSum.coeAddMonoidHom (homogeneousSubmodule (Fin 3) A)) := by
    apply DirectSum.addHom_ext
    intro n x
    simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    rfl
  have h' := DFunLike.congr_fun h
    (DirectSum.decompose (homogeneousSubmodule (Fin 3) A) p)
  change _ = quotientMap W
    ((DirectSum.decompose (homogeneousSubmodule (Fin 3) A)).symm
      (DirectSum.decompose (homogeneousSubmodule (Fin 3) A) p)) at h'
  simpa [quotientSum] using! h'

private def quotientDecomposition : DirectSum.Decomposition (degree W) :=
  DirectSum.Decomposition.ofAddHom (degree W) (quotientDecompose W)
    (by
      ext x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact recompose_quotientSum W p)
    (by
      apply DirectSum.addHom_ext
      intro n x
      obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.property
      have hx : x = quotientPiece W n ⟨p, hp⟩ := Subtype.ext hpx.symm
      subst x
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.id_apply]
      rw [show (quotientPiece W n ⟨p, hp⟩ : CoordinateRing W) = quotientMap W p from rfl,
        quotientDecompose_mk]
      change DirectSum.map (quotientPiece W)
        (DirectSum.decompose (homogeneousSubmodule (Fin 3) A) p) = _
      rw [DirectSum.decompose_of_mem _ hp, DirectSum.map_of])

instance gradedRing : GradedRing (degree W) where
  toDecomposition := quotientDecomposition W
  one_mem := Submodule.mem_map.mpr ⟨1, SetLike.one_mem_graded _, (quotientMap W).map_one⟩
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hy
    exact Submodule.mem_map.mpr
      ⟨p * q, SetLike.mul_mem_graded hp hq, (quotientMap W).map_mul p q⟩

/-- The scheme of the displayed homogeneous cubic, with the constructed quotient grading. -/
def projectiveScheme : Scheme.{u} := Proj (degree W)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.cubicIdeal_homogeneous
#print axioms VasiuICM.WeierstrassCubic.gradedRing
