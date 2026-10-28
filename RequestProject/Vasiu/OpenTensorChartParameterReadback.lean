import RequestProject.Vasiu.IdentityChartSpecSquares

/-! Literal section readback on an open Spec chart from its actual projection
square. This derives the equality consumed by the Cartier transport receiver. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

private theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

theorem openTensorChart_parameter_readback
    {X Y : Scheme.{u}} {Q : CommRingCat.{u}}
    (f : Y ⟶ X) (k : Spec Q ⟶ Y) [IsOpenImmersion k]
    (U : X.affineOpens) (v : Γ(X,U.1) ⟶ Q)
    (h : k ''ᵁ (⊤ : (Spec Q).Opens) ≤ f ⁻¹ᵁ U.1)
    (hk : k ≫ f = Spec.map v ≫ U.2.fromSpec) (t : Γ(X,U.1)) :
    (Scheme.ΓSpecIso Q).hom ((k.appIso ⊤).hom
      ((f.appLE U.1 (k ''ᵁ ⊤) h) t)) = v t := by
  have htop : (⊤ : (Spec Γ(X,U.1)).Opens) ≤ U.2.fromSpec ⁻¹ᵁ U.1 := by
    rw [U.2.fromSpec_preimage_self]
  have hfrom : U.2.fromSpec.appLE U.1 ⊤ htop =
      (Scheme.ΓSpecIso Γ(X,U.1)).inv := by
    simp only [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc,
      ← Functor.map_comp]
    change (Scheme.ΓSpecIso Γ(X,U.1)).inv ≫
      (Spec Γ(X,U.1)).presheaf.map (𝟙 (Opposite.op ⊤)) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hmap : f.appLE U.1 (k ''ᵁ ⊤) h ≫ (k.appIso ⊤).hom =
      (Scheme.ΓSpecIso Γ(X,U.1)).inv ≫ (Spec.map v).appTop := by
    rw [Scheme.Hom.appIso_hom', ← hfrom]
    change f.appLE U.1 (k ''ᵁ ⊤) h ≫
      k.appLE (k ''ᵁ ⊤) ⊤ _ =
      U.2.fromSpec.appLE U.1 ⊤ htop ≫ (Spec.map v).appLE ⊤ ⊤ (by simp)
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom hk _ _ _ _
  have ht := ConcreteCategory.congr_hom hmap t
  have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality v) t
  have he : (k.appIso ⊤).hom ((f.appLE U.1 (k ''ᵁ ⊤) h) t) =
      (Scheme.ΓSpecIso Q).inv (v t) := ht.trans hn.symm
  rw [he, Iso.inv_hom_id_apply]
end VasiuICM
#print axioms VasiuICM.openTensorChart_parameter_readback
