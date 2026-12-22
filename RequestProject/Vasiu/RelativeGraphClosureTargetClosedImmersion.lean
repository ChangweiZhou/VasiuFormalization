import RequestProject.Vasiu.RelativeGraphClosureTargetRelation
import RequestProject.Vasiu.ClosedProductMapTargetRestriction
import RequestProject.Vasiu.ClosedGraphProjectionCancellation

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X P S : Scheme.{u}} (p : X ⟶ S) (q : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : a ≫ q = U.ι ≫ p)
  [IsSeparated p] [QuasiSeparated q] [QuasiCompact U.ι]
  (V : P.Opens) (c : V.toScheme ⟶ X) (hc : c ≫ p = V.ι ≫ q)
  (aV : U.toScheme ⟶ V.toScheme) (haV : aV ≫ V.ι = a)
  (horiginal : aV ≫ c = U.ι)

include hc haV horiginal in
theorem relativeGraphClosure_target_restriction_isClosedImmersion :
    IsClosedImmersion (relativeGraphClosureToProperFactor p q U a ha ∣_ V) := by
  let γ := (relativeChartGraph p q U a ha).imageι
  let γV := productMapTargetRestriction p q γ V
  have hrel : γV ≫ pullback.fst p (V.ι ≫ q) =
      (γV ≫ pullback.snd p (V.ι ≫ q)) ≫ c := by
    change productMapTargetRestriction p q γ V ≫ pullback.fst p (V.ι ≫ q) = _
    simp only [γV,productMapTargetRestriction,pullback.lift_fst,pullback.lift_snd]
    exact relativeGraphClosure_target_relation p q U a ha V c hc aV haV horiginal
  have hclosed := closedImmersion_projection_of_graph_relation p (V.ι ≫ q)
    c hc γV hrel
  change IsClosedImmersion ((γ ≫ pullback.snd p q) ∣_ V)
  simpa only [γV,productMapTargetRestriction,pullback.lift_snd] using! hclosed

end VasiuICM
#print axioms VasiuICM.relativeGraphClosure_target_restriction_isClosedImmersion
