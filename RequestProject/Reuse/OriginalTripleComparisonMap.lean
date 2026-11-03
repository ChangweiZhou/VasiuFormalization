import RequestProject.Reuse.GenericBaseChangeWordEpi
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X Y S T : Scheme.{u}} (p : X ⟶ T) (b : S ⟶ T) (a : Y ⟶ S)
  (e : pullback p b ≅ Y) (he : e.inv ≫ pullback.snd p b = a)
  (q : Y ⟶ X) (hq : q ≫ p = a ≫ b) (heq : e.inv ≫ pullback.fst p b = q)

include heq in
theorem originalTripleComparison_map :
    (originalTripleBaseChangeComparison p b a e he).hom ≫ operationTripleMap a p b q hq =
      pullback.fst (pullback.fst (pullback.fst p p ≫ p) p ≫ (pullback.fst p p ≫ p)) b := by
  subst q
  exact baseChangeWordTriple_comparison p b a e he
end VasiuICM
