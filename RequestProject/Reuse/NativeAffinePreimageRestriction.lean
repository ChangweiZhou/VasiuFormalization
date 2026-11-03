import RequestProject.Reuse.FiniteFlatAffineSections

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

/-- Localization of literal coordinate sections under their literal restriction algebra. -/
theorem nativeAffinePreimageRestriction_localization
    {D T : Scheme.{u}} (g : D ⟶ T) [IsFinite g]
    (V : T.affineOpens) (r : Γ(T,V)) :
    let i : g ⁻¹ᵁ T.basicOpen r ⟶ g ⁻¹ᵁ V :=
      homOfLE (g.preimage_mono (T.basicOpen_le r))
    letI := (D.presheaf.map i.op).hom.toAlgebra
    IsLocalization.Away (g.app V r) Γ(D,g ⁻¹ᵁ T.basicOpen r) := by
  exact (V.2.preimage g).isLocalization_of_eq_basicOpen (g.app V r)
    (homOfLE (g.preimage_mono (T.basicOpen_le r))) (g.preimage_basicOpen r)

/-- The actual g.app square, with both edges the native sheaf restrictions. -/
theorem nativeAffinePreimageRestriction_square
    {D T : Scheme.{u}} (g : D ⟶ T)
    (V : T.affineOpens) (r : Γ(T,V)) :
    T.presheaf.map (homOfLE (T.basicOpen_le r)).op ≫ g.app (T.basicOpen r) =
      g.app V ≫ D.presheaf.map
        (homOfLE (g.preimage_mono (T.basicOpen_le r))).op := by
  exact g.naturality (homOfLE (T.basicOpen_le r)).op

end VasiuICM
#print axioms VasiuICM.nativeAffinePreimageRestriction_localization
#print axioms VasiuICM.nativeAffinePreimageRestriction_square
