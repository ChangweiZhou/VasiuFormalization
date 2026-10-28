import RequestProject.Vasiu.CoefficientAdicQuotientRightExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Native short-complex right exactness of coefficient quotients. The
left arrow need NOT remain mono. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R) (a : ℕ)

theorem coefficientAdic_shortComplex_rightExact
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) :
    (S.map (coefficientAdicQuotientFunctor R I a)).Exact ∧
      Function.Surjective ((S.map (coefficientAdicQuotientFunctor R I a)).g) := by
  constructor
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    exact coefficientAdicQuotientFunctor_map_exact_of_exact_surjective R I a
      S.X₁ S.X₂ S.X₃ S.f S.g
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
      hS.moduleCat_surjective_g
  · exact coefficientAdicQuotientFunctor_map_surjective R I a S.X₂ S.X₃ S.g
      hS.moduleCat_surjective_g

theorem coefficientAdic_cochain_shortComplex_rightExact
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ)) (hS : S.ShortExact) :
    (S.map ((coefficientAdicQuotientFunctor R I a).mapHomologicalComplex
      (ComplexShape.up ℕ))).Exact ∧
    ∀ q, Function.Surjective
      ((S.map ((coefficientAdicQuotientFunctor R I a).mapHomologicalComplex
        (ComplexShape.up ℕ))).g.f q) := by
  have hdegree (q : ℕ) :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS q
  constructor
  · apply HomologicalComplex.exact_of_degreewise_exact
    intro q
    exact (coefficientAdic_shortComplex_rightExact R I a
      (S.map (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) q)) (hdegree q)).1
  · intro q
    exact (coefficientAdic_shortComplex_rightExact R I a
      (S.map (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) q)) (hdegree q)).2

end VasiuICM
#print axioms VasiuICM.coefficientAdic_shortComplex_rightExact
#print axioms VasiuICM.coefficientAdic_cochain_shortComplex_rightExact
