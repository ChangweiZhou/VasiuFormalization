import Mathlib.AlgebraicGeometry.Gluing

/-! Explicitly typed exact Scheme.GlueData carrier/inclusion aliases.
Opaque certificates expose the literal native overlap square. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedNativeGlue

/-- Exactly G.glued, not a newly chosen isomorphic scheme. -/
def nativeGlued (G : Scheme.GlueData) : Scheme := G.glued

def nativeInclusion (G : Scheme.GlueData) (a : G.J) :
    G.U a ⟶ nativeGlued G := G.ι a

theorem nativeGlued_eq (G : Scheme.GlueData) :
    nativeGlued G = G.glued := rfl

theorem nativeInclusion_eq (G : Scheme.GlueData) (a : G.J) :
    nativeInclusion G a = G.ι a := rfl

/-- The right leg is the native transition followed by the opposite inclusion. -/
theorem nativeOverlap_isPullback (G : Scheme.GlueData) (a b : G.J) :
    IsPullback (G.f a b) (G.t a b ≫ G.f b a)
      (nativeInclusion G a) (nativeInclusion G b) :=
  IsPullback.of_isLimit (G.vPullbackConeIsLimit a b)

end VasiuICM.TypedNativeGlue
