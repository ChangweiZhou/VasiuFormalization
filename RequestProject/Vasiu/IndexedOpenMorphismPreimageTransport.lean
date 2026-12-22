import Mathlib.AlgebraicGeometry.Restrict

/-! Small dependent-index transport for the exact preimage of an open.
This keeps scalar-index equality casts opaque in native quotient applications. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
universe u v

theorem indexedOpenMorphism_preimage_transport {I : Type v} {X : Scheme.{u}}
    (U : I → X.Opens) (Y : I → Scheme.{u})
    (q : ∀ i, (U i).toScheme ⟶ Y i)
    {i j : I} (h : i = j) (V : (Y j).Opens) (W : X.Opens)
    (hq : q j ⁻¹ᵁ V = (U j).ι ⁻¹ᵁ W) :
    (q i ≫ eqToHom (congrArg Y h)) ⁻¹ᵁ V = (U i).ι ⁻¹ᵁ W := by
  cases h
  simpa only [eqToHom_refl, Category.comp_id] using! hq

#print axioms indexedOpenMorphism_preimage_transport
end VasiuICM
