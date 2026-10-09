import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge
import RequestProject.Crystalline.TorsionScheme
import RequestProject.Reuse.AnthropicDrinfeldBasis

/-!
# Intrinsic full-level basis condition

The basis condition is equality of the product of the graphs of the actual
linear combinations with the ideal of the literal intrinsic torsion kernel.
This carrier-preserving identification is independent of the finite representing
algebra construction.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

/-- The sum of graphs of the actual `n²` combinations of two sections. -/
abbrev basisDivisorOver (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t G.hom) :
    (pullback G.hom t).IdealSheafData :=
  G.toAnthropicRelativeGroupLaw.basisDivisorOver n t P Q

/-- The ideal of the base change of the actual `[n]`-kernel. -/
def torsionIdealOver (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) : (pullback G.hom t).IdealSheafData :=
  (G.torsionIncl n).ker.comap (pullback.fst G.hom t)

/-- Genuine intrinsic Drinfeld basis condition on the original group carrier. -/
abbrev IsDrinfeldBasisOver (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t G.hom) : Prop :=
  G.toAnthropicRelativeGroupLaw.IsDrinfeldBasisOver n t P Q

theorem toAnthropicRelativeGroupLaw_torsionIdealOver (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    G.toAnthropicRelativeGroupLaw.torsionIdealOver n t = G.torsionIdealOver n t := by
  exact congrArg₂
    (fun (m : G.carrier ⟶ G.carrier) (e : Spec (CommRingCat.of R) ⟶ G.carrier) =>
      (pullback.fst m e).ker.comap (pullback.fst G.hom t))
    (G.toAnthropicRelativeGroupLaw_schemeNsmul n) G.toAnthropicRelativeGroupLaw_one

/-- Morphism properties of the donor kernel structure map are exactly those
of the literal intrinsic torsion structure map. -/
theorem toAnthropicRelativeGroupLaw_schemeKerStr_property
    (P : MorphismProperty Scheme.{u}) (n : ℕ) :
    P (G.toAnthropicRelativeGroupLaw.schemeKerStr n) ↔ P (G.torsion n).hom := by
  have h := congrArg₂
    (fun (m : G.carrier ⟶ G.carrier) (e : Spec (CommRingCat.of R) ⟶ G.carrier) =>
      P (pullback.snd m e))
    (G.toAnthropicRelativeGroupLaw_schemeNsmul n) G.toAnthropicRelativeGroupLaw_one
  exact h.to_iff

theorem isDrinfeldBasisOver_iff (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t G.hom) :
    G.IsDrinfeldBasisOver n t P Q ↔ G.basisDivisorOver n t P Q = G.torsionIdealOver n t := by
  unfold IsDrinfeldBasisOver RelativeGroupLaw.IsDrinfeldBasisOver
  rw [G.toAnthropicRelativeGroupLaw_torsionIdealOver]

end VasiuICM.CommGroupSchemeOver
