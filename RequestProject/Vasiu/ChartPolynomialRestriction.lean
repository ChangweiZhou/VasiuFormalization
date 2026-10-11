import RequestProject.Vasiu.IdentityChartAugmentation
import Mathlib.Algebra.BigOperators.Fin

/-! # Original chart polynomials commute with simultaneous base restriction -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators

namespace VasiuICM.IdentityChart

variable {X S : Scheme.{u}} (p : X ⟶ S)

theorem appLE_restrict_compat
    (U U' : X.Opens) (V V' : S.Opens)
    (hU : U' ≤ U) (hV : V' ≤ V)
    (hUV : U ≤ p ⁻¹ᵁ V) (hUV' : U' ≤ p ⁻¹ᵁ V') (a : Γ(S, V)) :
    X.presheaf.map (homOfLE hU).op ((p.appLE V U hUV).hom a) =
      (p.appLE V' U' hUV').hom (S.presheaf.map (homOfLE hV).op a) := by
  have h : p.appLE V U hUV ≫ X.presheaf.map (homOfLE hU).op =
      S.presheaf.map (homOfLE hV).op ≫ p.appLE V' U' hUV' := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  exact congrArg (fun f => f.hom a) h

theorem truncatedPolynomial_restrict
    (U U' : X.Opens) (V V' : S.Opens)
    (hU : U' ≤ U) (hV : V' ≤ V)
    (hUV : U ≤ p ⁻¹ᵁ V) (hUV' : U' ≤ p ⁻¹ᵁ V')
    (n : ℕ) (a : Fin n → Γ(S, V)) (t : Γ(X, U)) :
    X.presheaf.map (homOfLE hU).op
        (∑ i : Fin n, (p.appLE V U hUV).hom (a i) * t ^ (i : ℕ)) =
      ∑ i : Fin n, (p.appLE V' U' hUV').hom
          (S.presheaf.map (homOfLE hV).op (a i)) *
        (X.presheaf.map (homOfLE hU).op t) ^ (i : ℕ) := by
  simp only [map_sum, map_mul, map_pow, appLE_restrict_compat p U U' V V' hU hV hUV hUV']

end VasiuICM.IdentityChart

#print axioms VasiuICM.IdentityChart.truncatedPolynomial_restrict
