import RequestProject.Vasiu.PushforwardHomSectionMap

/-! Literal restriction naturality on ORIGINAL source and target sections. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

theorem pushforwardHomSectionMap_restrict {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : X.Modules) (N : Y.Modules)
    (φ : (Scheme.Modules.pushforward g).obj M ⟶ N)
    {U V : Y.Opens} (hVU : V ≤ U) (s : Γ(M,g ⁻¹ᵁ U)) :
    N.presheaf.map (homOfLE hVU).op (pushforwardHomSectionMap g M N φ U s) =
      pushforwardHomSectionMap g M N φ V
        (M.presheaf.map (homOfLE (g.preimage_mono hVU)).op s) := by
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf φ).naturality (homOfLE hVU).op) s
  exact hn.symm

end VasiuICM
#print axioms VasiuICM.pushforwardHomSectionMap_restrict
