import RequestProject.Vasiu.ModuleFramePrincipalParts

/-! # The literal coefficient of a unit map restricts with its frame -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

theorem unitMap_frame_coefficient_restrict {X : Scheme.{u}} {M : X.Modules}
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U V : X.Opens) (hVU : V ≤ U) (η : Γ(M, U)) (c : Γ(X, U))
    (hφ : Scheme.Modules.Hom.app φ U (1 : Γ(X, U)) =
      HSMul.hSMul (α := Γ(X, U)) (β := Γ(M, U)) c η) :
    Scheme.Modules.Hom.app φ V (1 : Γ(X, V)) =
      HSMul.hSMul (α := Γ(X, V)) (β := Γ(M, V))
        (X.presheaf.map (homOfLE hVU).op c) (M.presheaf.map (homOfLE hVU).op η) := by
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf φ).naturality (homOfLE hVU).op) (1 : Γ(X, U))
  change Scheme.Modules.Hom.app φ V (X.presheaf.map (homOfLE hVU).op (1 : Γ(X, U))) =
    M.presheaf.map (homOfLE hVU).op (Scheme.Modules.Hom.app φ U (1 : Γ(X, U))) at hn
  rw [map_one, hφ, Scheme.Modules.map_smul] at hn
  exact hn

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.unitMap_frame_coefficient_restrict
