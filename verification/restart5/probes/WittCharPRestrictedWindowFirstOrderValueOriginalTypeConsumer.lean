import RequestProject.Reuse.WittCharPRestrictedWindowFirstOrderValue
/-! M1906 UNCOMPILED native body/type/instance consumers. -/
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

-- The initial value really is the finite sum of the actual inclusion maps.
example (r : ℕ) (b : Fin r → (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) :
    wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b =
    ∑ i, ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) i)).hom (b i) := rfl

-- The chosen tangent is the actual ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X) value, with its original quotient module.
example :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
      X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge;
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A)) : Type (max uA uP)) = wittCharPModuleChosenTangent p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      A X.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  rfl

-- Explicit at-zero readback prevents any appeal to functor additivity on Hom sets.
example (z : (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) :
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (X := squareZeroModuleNilObject A A) (Y := squareZeroModuleNilObject A A) (VasiuSquareZeroModule.map A A A
      ((0 : A) • (LinearMap.id : A →ₗ[A] A)))).hom z = 0 :=
  wittCharPRestrictedWindowFirstOrder_zero_scalar p A k ρ hρ n hn X z

-- Literal projection-inclusion delta action.
example (r : ℕ) (i j : Fin r)
    (z : (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) :
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (TruncatedPolynomialNilAlgebra.coordinateProjection A (Fin r) j)).hom
      (((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) i)).hom z) =
    if j = i then z else 0 :=
  wittCharPRestrictedWindowFirstOrder_coordinate p A k ρ hρ n hn X r i j z

example (r : ℕ) (b : Fin r → (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) (j : Fin r) :
    ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X)).map (TruncatedPolynomialNilAlgebra.coordinateProjection A (Fin r) j)).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b) = b j :=
  wittCharPRestrictedWindowFirstOrderValue_projection p A k ρ hρ n hn X r b j

example (b : Fin 0 → (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) :
    wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X 0 b = 0 := by
  simp [wittCharPRestrictedWindowFirstOrderValue]
end VasiuICM
