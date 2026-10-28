import RequestProject.Vasiu.RelativeGraphClosureTargetClosedImmersion
import RequestProject.Vasiu.RelativeGraphClosureCoordinateCover
import RequestProject.Vasiu.ClosedRestrictionsUnionImmersion
import RequestProject.Vasiu.CoordinateOpenInverseBridge

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- A genuine graph-closure immersion obtained from actual chart embeddings.
Both local closedness and target-preimage coverage are proved, not assumed. -/
theorem relativeGraphClosure_factor_isImmersion_of_chart_cover
    {X P S : Scheme.{u}} (p : X ⟶ S) [IsSeparated p]
    (pP : P ⟶ S) [QuasiSeparated pP]
    (W : X.Opens) [QuasiCompact W.ι]
    (d : W.toScheme ⟶ P) (hd : d ≫ pP = W.ι ≫ p)
    {ι : Type v} (U : ι → X.Opens) (hcover : (⨆ i, U i) = ⊤)
    (hWU : ∀ i, W ≤ U i)
    (Z : ι → Scheme.{u}) (j : ∀ i, (U i).toScheme ⟶ Z i)
    [∀ i, IsOpenImmersion (j i)]
    (q : ∀ i, Z i ⟶ S) [∀ i, IsSeparated (q i)]
    (hj : ∀ i, j i ≫ q i = (U i).ι ≫ p)
    (ρ : ∀ i, P ⟶ Z i) (hρ : ∀ i, ρ i ≫ q i = pP)
    (hcoord : ∀ i, d ≫ ρ i = X.homOfLE (hWU i) ≫ j i) :
    IsImmersion (relativeGraphClosureToProperFactor p pP W d hd) := by
  let V : ι → P.Opens := fun i => ρ i ⁻¹ᵁ (j i).opensRange
  let k := relativeGraphClosureToProperFactor p pP W d hd
  have hclosed : ∀ i, IsClosedImmersion (k ∣_ V i) := by
    intro i
    obtain ⟨c,aV,hc,haV,hac,_⟩ := exists_coordinateOpen_inverse_bridge
      p (q i) pP (U i).ι (j i) (hj i).symm (ρ i) (hρ i)
      d (X.homOfLE (hWU i)) W.ι (hcoord i) (by simp)
    exact relativeGraphClosure_target_restriction_isClosedImmersion
      p pP W d hd (V i) c hc aV haV hac
  have hpre : (⨆ i, k ⁻¹ᵁ V i) = ⊤ := by
    apply relativeGraphClosure_coordinate_preimages_cover p pP W d hd U hcover V
    intro i
    exact relativeGraphClosure_source_le_coordinate_preimage
      p pP W d hd (q i) (ρ i) (hρ i) (U i) (hWU i) (j i) (hj i)
      (hcoord i) (j i).opensRange (j i).isoOpensRange.hom
      (by simp)
  letI : ∀ i, IsClosedImmersion (k ∣_ V i) := hclosed
  exact isImmersion_of_closed_target_restrictions k V hpre

end VasiuICM
#print axioms VasiuICM.relativeGraphClosure_factor_isImmersion_of_chart_cover
