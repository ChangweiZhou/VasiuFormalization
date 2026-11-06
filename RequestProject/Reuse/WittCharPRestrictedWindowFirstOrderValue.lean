import RequestProject.Reuse.FirstOrderCoordinateProjections
import RequestProject.Reuse.WittCharPRestrictedWindowNilFunctor
import RequestProject.Reuse.WittCharPModuleChosenTangentLinear
import RequestProject.Reuse.WittCharPModuleChosenTangentFunctorReadback

/-! M1906 UNCOMPILED DRAFT. A prescribed first-order value, for an arbitrary
finite tangent family. No basis, coordinate bijection, or representation claim.
The test universe is explicitly the base universe; residue/window universes stay independent. -/
noncomputable section
open CategoryTheory
open scoped BigOperators
namespace VasiuICM
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (X : WeakFrameWindow.{uA,uP}
  (wittCharPRestrictedSubring p A k ρ hρ n hn)
  (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
  (wittCharPRestrictedFrobenius p A k ρ hρ n hn)
  (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))

/-- Literal sum in the actual first-order value of the original window functor. -/
def wittCharPRestrictedWindowFirstOrderValue (r : ℕ) (b : Fin r → (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) : (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).obj ((TruncatedPolynomialNilAlgebra.finiteObject A) r 1) :=
  ∑ i, ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) i)).hom (b i)

/-- Exact body, retained separately for later evaluation/fiber arguments. -/
theorem wittCharPRestrictedWindowFirstOrderValue_eq_sum (r : ℕ) (b : Fin r → (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) :
    wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b =
    ∑ i, ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) i)).hom (b i) := rfl

/-- Zero scalar acts by zero in the literal original window functor value. -/
theorem wittCharPRestrictedWindowFirstOrder_zero_scalar
    (z : (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) :
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map
      (X := squareZeroModuleNilObject A A) (Y := squareZeroModuleNilObject A A)
      (VasiuSquareZeroModule.map A A A ((0 : A) • (LinearMap.id : A →ₗ[A] A)))).hom z = 0 := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge
    X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective
  have hz : wittCharPModuleChosenTangentMap p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      A A ((0 : A) • (LinearMap.id : A →ₗ[A] A)) X.quotient_projective z = 0 := by
    rw [← wittCharPModuleChosenTangentModule_smul p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      A X.quotient_projective (0 : A) z]
    exact zero_smul A (show wittCharPModuleChosenTangent p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      A X.quotient_projective from z)
  change wittCharPModuleChosenTangentMap p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A A ((0 : A) • (LinearMap.id : A →ₗ[A] A)) X.quotient_projective z = 0
  exact hz

/-- Delta readback is derived from the actual maps; no projection premise. -/
theorem wittCharPRestrictedWindowFirstOrder_coordinate (r : ℕ) (i j : Fin r) (z : (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) :
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (TruncatedPolynomialNilAlgebra.coordinateProjection A (Fin r) j)).hom
      (((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) i)).hom z) =
    if j = i then z else 0 := by
  classical
  let inc : squareZeroModuleNilObject A A ⟶ (TruncatedPolynomialNilAlgebra.finiteObject A) r 1 :=
    TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) i
  let pr : (TruncatedPolynomialNilAlgebra.finiteObject A) r 1 ⟶ squareZeroModuleNilObject A A :=
    TruncatedPolynomialNilAlgebra.coordinateProjection A (Fin r) j
  have hcomp : ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map pr).hom (((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map inc).hom z) = ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (inc ≫ pr)).hom z :=
    (congrArg (fun f => f.hom z) ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map_comp inc pr)).symm
  change ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map pr).hom (((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map inc).hom z) = _
  rw [hcomp]
  by_cases h : j = i
  · have hid : inc ≫ pr = 𝟙 (squareZeroModuleNilObject A A) := by
      ext a
      change A at a
      change TruncatedPolynomialNilAlgebra.coordinateProjection A (Fin r) j
        (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) i
          (VasiuSquareZeroModule.ofModule A a)) = VasiuSquareZeroModule.ofModule A a
      rw [TruncatedPolynomialNilAlgebra.coordinateProjection_coordinateInclusion]
      change a * (if j = i then 1 else 0) = a
      simp [h]
    rw [hid, (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map_id]
    simp [h]
  · have hzero : inc ≫ pr = VasiuSquareZeroModule.map A A A
        ((0 : A) • (LinearMap.id : A →ₗ[A] A)) := by
      ext a
      change A at a
      change TruncatedPolynomialNilAlgebra.coordinateProjection A (Fin r) j
        (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) i
          (VasiuSquareZeroModule.ofModule A a)) =
        VasiuSquareZeroModule.ofModule A (((0 : A) • (LinearMap.id : A →ₗ[A] A)) a)
      rw [TruncatedPolynomialNilAlgebra.coordinateProjection_coordinateInclusion]
      change a * (if j = i then 1 else 0) = 0 * a
      simp [h]
    rw [hzero]
    rw [wittCharPRestrictedWindowFirstOrder_zero_scalar p A k ρ hρ n hn X z]
    simp [h]

/-- Every prescribed coordinate is read back, including the empty-family case. -/
theorem wittCharPRestrictedWindowFirstOrderValue_projection
    (r : ℕ) (b : Fin r → (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) (j : Fin r) :
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (TruncatedPolynomialNilAlgebra.coordinateProjection A (Fin r) j)).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b) = b j := by
  classical
  rw [wittCharPRestrictedWindowFirstOrderValue_eq_sum, map_sum]
  simp only [wittCharPRestrictedWindowFirstOrder_coordinate]
  simp
end VasiuICM
set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue_eq_sum
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue_eq_sum
#check @VasiuICM.wittCharPRestrictedWindowFirstOrder_zero_scalar
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrder_zero_scalar
#check @VasiuICM.wittCharPRestrictedWindowFirstOrder_coordinate
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrder_coordinate
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue_projection
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue_projection
