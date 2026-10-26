import RequestProject.Vasiu.OpenRestrictionModuleLocalization
import RequestProject.Vasiu.SpecPushforwardDifferentialCounit

/-! The genuine canonical counit on an actual affine chart of the ORIGINAL
pushforward differential sheaf. The original module is restricted literally;
it is never replaced by differentials of a new structure morphism. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace VasiuICM

/-- Actual affine-chart restriction of any module with original localized
basic restrictions is the tilde of its actual global sections. -/
theorem affineChart_isIso_fromTildeΓ_of_localized_restrictions
    {Y : Scheme.{u}} (M : Y.Modules) (U : Y.Opens) (hU : IsAffineOpen U)
    (h : ∀ b : Γ(Y,U),
      letI : Module Γ(Y,U) Γ(M,Y.basicOpen b) :=
        Module.compHom _ (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
      IsLocalizedModule (Submonoid.powers b) (originalModuleBasicRestriction M b)) :
    IsIso ((M.restrict hU.fromSpec).fromTildeΓ) := by
  apply isIso_fromTildeΓ_of_localized_restrictions
  intro r
  apply specModule_basicRestriction_isLocalizedModule
  intro a
  apply restrict_basicRestriction_isLocalizedModule
  have hi : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have hh : ∀ b : Γ(Y,hU.fromSpec ''ᵁ ⊤),
      letI : Module Γ(Y,hU.fromSpec ''ᵁ ⊤) Γ(M,Y.basicOpen b) :=
        Module.compHom _ (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
      IsLocalizedModule (Submonoid.powers b) (originalModuleBasicRestriction M b) := by
    rw [hi]
    exact h
  exact hh ((hU.fromSpec.appIso ⊤).inv a)

/-- On every actual affine target chart, the source counit for the restricted
ORIGINAL pushforward differential sheaf is produced, not assumed. -/
theorem affineChart_pushforward_originalDifferential_isIso_fromTildeΓ
    {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ Y) [IsAffineHom g]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    IsIso ((((pushforward g).obj sX.kaehler).restrict hU.fromSpec).fromTildeΓ) := by
  apply affineChart_isIso_fromTildeΓ_of_localized_restrictions
  intro b
  exact pushforward_originalDifferentialBasicRestriction_isLocalizedModule sX g U hU b

end VasiuICM
#print axioms VasiuICM.affineChart_isIso_fromTildeΓ_of_localized_restrictions
#print axioms VasiuICM.affineChart_pushforward_originalDifferential_isIso_fromTildeΓ
