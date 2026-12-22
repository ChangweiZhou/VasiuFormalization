import RequestProject.Vasiu.ModularAdelicDoubleQuotientComparison
import RequestProject.Vasiu.StandardModularExactGenericObjects

/-! Native product-group coordinates used immediately by the exact toric
adelic quotient projection. The level remains the literal production level. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.ToricProductPointCoordinates
open ModularCurveShimura AffineGroupHopf

abbrev Torus := multiplicativeGroup ℚ

def pointsEquiv (A : Type) [CommRing A] [Algebra ℚ A] :
    ModularCurveToricTarget.group.Points A ≃* rationalGroup.Points A × Torus.Points A :=
  pointsDirectProductEquiv (G := rationalGroup) (H := Torus) (A := A)

@[simp] theorem pointsEquiv_fst (A : Type) [CommRing A] [Algebra ℚ A]
    (x : ModularCurveToricTarget.group.Points A) :
    (pointsEquiv A x).1 = Hom.pointsMap (A := A) ModularCurveToricTarget.toCover x := rfl

@[simp] theorem pointsEquiv_snd (A : Type) [CommRing A] [Algebra ℚ A]
    (x : ModularCurveToricTarget.group.Points A) :
    (pointsEquiv A x).2 = Hom.pointsMap (A := A) ModularCurveToricTarget.toTorus x := rfl

theorem pointsEquiv_scalar (q : ModularCurveToricTarget.group.Points ℚ) :
    pointsEquiv RationalFiniteAdeleRing
      (rationalPointToFiniteAdele ModularCurveToricTarget.group q) =
    (rationalPointToFiniteAdele rationalGroup (pointsEquiv ℚ q).1,
      rationalPointToFiniteAdele Torus (pointsEquiv ℚ q).2) := by
  apply Prod.ext
  · apply Points.ext
    intro a
    rfl
  · apply Points.ext
    intro b
    rfl

@[simp] theorem pointsEquiv_symm_scalar (q : rationalGroup.Points ℚ) (r : Torus.Points ℚ) :
    rationalPointToFiniteAdele ModularCurveToricTarget.group ((pointsEquiv ℚ).symm (q, r)) =
      (pointsEquiv RationalFiniteAdeleRing).symm
        (rationalPointToFiniteAdele rationalGroup q, rationalPointToFiniteAdele Torus r) := by
  apply (pointsEquiv RationalFiniteAdeleRing).injective
  rw [pointsEquiv_scalar, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem mem_productionLevel_iff (p : ℕ) (hp : p.Prime)
    (c : ModularPrincipalLevelIndex p) (x : ModularCurveToricTarget.group.Points RationalFiniteAdeleRing) :
    x ∈ (toricTargetPrimeToPFiniteAdelicLevel p hp c).subgroup ↔
      (pointsEquiv RationalFiniteAdeleRing x).1 ∈
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp c).subgroup ∧
      (pointsEquiv RationalFiniteAdeleRing x).2 ∈
        multiplicativePrimeToPAssembledPrincipalSubgroup p hp c.1 := Iff.rfl

/-- Rational conjugation acts only through the actual cover projection. -/
def hodgeDomain : RationalHodgeDomain ModularCurveToricTarget.group := by
  letI : MulAction RationalGL2 ModularCurveShimura.HodgeDomain :=
    modularRationalHodgeDomain.rationalPointAction
  exact { carrier := ModularCurveShimura.HodgeDomain
          rationalPointAction := MulAction.compHom ModularCurveShimura.HodgeDomain
            ((MonoidHom.fst _ _).comp (pointsEquiv ℚ).toMonoidHom) }

#print axioms pointsEquiv_scalar
#print axioms pointsEquiv_symm_scalar
#print axioms mem_productionLevel_iff
#print axioms hodgeDomain
end VasiuICM.ToricProductPointCoordinates
