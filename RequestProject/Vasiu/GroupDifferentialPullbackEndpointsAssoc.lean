import RequestProject.Vasiu.GroupDifferentialPullbackEndpointsCore

/-! Exact unchanged declaration split from GroupDifferentialPullbackEndpoints
SHA256 de3dd2cb92b9021bc8c7e2396874dc2a62a9df640cfb4dd38b1893e52ec3da6d.
Only file boundaries/imports change; fixed per-file checking budget retained. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ModulePullbackCoherence
open Scheme.Modules
variable {X Y Z P Q : Scheme.{u}}

/-- A composite endpoint is compatible with one more pullback factor. -/
theorem endpoint_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ Q)
    (g' : X ⟶ Z) (h : f ≫ g = g') (M : Q.Modules) :
    (pullback f).mapIso ((pullbackComp g k).app M) ≪≫
      endpoint f (g ≫ k) (g' ≫ k) (by rw [← Category.assoc, h]) M =
    endpoint f g g' h ((pullback k).obj M) ≪≫ (pullbackComp g' k).app M := by
  subst g'
  apply Iso.ext
  simp only [endpoint, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id]
  simpa only [pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id] using comp_assoc f g k M

/-- Threefold comparison with prescribed endpoints for both composites. -/
theorem endpoint_assoc_congr (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ Q)
    (b : Y ⟶ Q) (c : X ⟶ Q) (hg : g ≫ k = b)
    (hfg : (f ≫ g) ≫ k = c) (hfb : f ≫ b = c) (M : Q.Modules) :
    (pullback f).mapIso (endpoint g k b hg M) ≪≫ endpoint f b c hfb M =
    (pullbackComp f g).app ((pullback k).obj M) ≪≫ endpoint (f ≫ g) k c hfg M := by
  apply Iso.ext
  simp only [endpoint, Iso.trans_hom, Iso.app_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((pullback f).map ((pullbackCongr hg).hom.app M)),
    comp_congr_right f hg M]
  simp only [Category.assoc]
  rw [comp_assoc_assoc]
  simp only [congr_trans]

end VasiuICM.ModulePullbackCoherence

#print axioms VasiuICM.ModulePullbackCoherence.endpoint_assoc
#print axioms VasiuICM.ModulePullbackCoherence.endpoint_assoc_congr
