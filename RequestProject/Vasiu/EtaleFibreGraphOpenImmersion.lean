import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-! Graphs over an étale morphism are open immersions on actual schemes.
This is a section argument and retains all scheme structure. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM

theorem etaleFibreGraph_isOpenImmersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Etale f] (a : X ⟶ X) (ha : a ≫ f = f) :
    IsOpenImmersion (pullback.lift (𝟙 X) a (by simpa using! ha.symm)) := by
  let l : X ⟶ pullback f f := pullback.lift (𝟙 X) a (by simpa using! ha.symm)
  have hl : l ≫ pullback.fst f f = 𝟙 X := pullback.lift_fst _ _ _
  letI : Mono l := mono_of_mono_fac hl
  letI : Etale (l ≫ pullback.fst f f) := by rw [hl]; infer_instance
  letI : Etale l := Etale.of_comp l (pullback.fst f f)
  exact IsOpenImmersion.of_flat_of_mono l

end VasiuICM
#print axioms VasiuICM.etaleFibreGraph_isOpenImmersion
