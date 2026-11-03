import RequestProject.Reuse.NativeAffinePreimageRestriction

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

/-- Localization of literal coordinate sections under their literal restriction algebra. -/
example
    {D T : Scheme.{u}} (g : D ⟶ T) [IsFinite g]
    (V : T.affineOpens) (r : Γ(T,V)) :
    let i : g ⁻¹ᵁ T.basicOpen r ⟶ g ⁻¹ᵁ V :=
      homOfLE (g.preimage_mono (T.basicOpen_le r))
    letI := (D.presheaf.map i.op).hom.toAlgebra
    IsLocalization.Away (g.app V r) Γ(D,g ⁻¹ᵁ T.basicOpen r) := nativeAffinePreimageRestriction_localization g V r

/-- The actual g.app square, with both edges the native sheaf restrictions. -/
example
    {D T : Scheme.{u}} (g : D ⟶ T)
    (V : T.affineOpens) (r : Γ(T,V)) :
    T.presheaf.map (homOfLE (T.basicOpen_le r)).op ≫ g.app (T.basicOpen r) =
      g.app V ≫ D.presheaf.map
        (homOfLE (g.preimage_mono (T.basicOpen_le r))).op := nativeAffinePreimageRestriction_square g V r

end VasiuICM
#print axioms VasiuICM.nativeAffinePreimageRestriction_localization
#print axioms VasiuICM.nativeAffinePreimageRestriction_square
