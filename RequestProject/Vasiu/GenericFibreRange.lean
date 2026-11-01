import RequestProject.Conditional.IntegralCanonicalModelGeometry
import Mathlib.AlgebraicGeometry.PullbackCarrier

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.ICMGeometry
variable {O : Type} [CommRing O]

theorem genericFibreProj_range_eq_preimage {Y : Scheme} (f : Y ⟶ baseScheme O) :
    Set.range (genericFibreProj f).base = f.base ⁻¹' Set.range (genericInclusion O).base := by
  exact Scheme.Pullback.range_fst f (genericInclusion O)

theorem genericFibreProj_range_preimage {X Y : Scheme}
    (q : X ⟶ Y) (f : Y ⟶ baseScheme O) :
    q.base ⁻¹' Set.range (genericFibreProj f).base =
      Set.range (genericFibreProj (q ≫ f)).base := by
  rw [genericFibreProj_range_eq_preimage, genericFibreProj_range_eq_preimage]
  rfl
end VasiuICM.ICMGeometry
#print axioms VasiuICM.ICMGeometry.genericFibreProj_range_preimage
