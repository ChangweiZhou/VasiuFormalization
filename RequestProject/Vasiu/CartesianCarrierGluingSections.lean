import RequestProject.Vasiu.CartesianCarrierGluing

/-! Original sections are preserved by the produced global pullback iso,
as literal scheme morphisms, not only on points. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S Y Z : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ Z) (F : S ⟶ Z)
  (C : S.OpenCover)
  (f : ∀ i : C.I₀, pullback p (C.f i) ⟶ Y)
  (hf : ∀ i j, pullback.fst (pullback.fst p (C.f i)) (pullback.fst p (C.f j)) ≫ f i =
    pullback.snd (pullback.fst p (C.f i)) (pullback.fst p (C.f j)) ≫ f j)
  (hcart : ∀ i, IsPullback (f i) (pullback.snd p (C.f i)) q (C.f i ≫ F))

theorem gluedCartesianCarrierIso_section
    (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    (t : Z ⟶ Y) (ht : t ≫ q = 𝟙 Z)
    (si : ∀ i, C.X i ⟶ pullback p (C.f i))
    (hsi : ∀ i, si i ≫ pullback.fst p (C.f i) = C.f i ≫ s)
    (hmark : ∀ i, si i ≫ f i = C.f i ≫ F ≫ t) :
    s ≫ (gluedCartesianCarrierIso p q F C f hf hcart).hom =
      pullback.lift (F ≫ t) (𝟙 S)
        (by rw [Category.assoc,ht,Category.comp_id,Category.id_comp]) := by
  apply pullback.hom_ext
  · rw [Category.assoc,gluedCartesianCarrierIso_hom_fst,pullback.lift_fst]
    exact gluedCartesianCarrierMap_section p C f hf s (F ≫ t) si hsi hmark
  · rw [Category.assoc,gluedCartesianCarrierIso_hom_snd,pullback.lift_snd,hs]
end VasiuICM
#print axioms VasiuICM.gluedCartesianCarrierIso_section
