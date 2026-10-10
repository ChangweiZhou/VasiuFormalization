import RequestProject.Vasiu.WeierstrassCubicScalingProjective

/-! # Actual projective isomorphisms from graded coordinate equivalences

The accepted homogeneous-localization maps glue on two corresponding actual
chart covers. Their local ring equivalences prove both global inverse laws.
This is the construction needed to realize a general Weierstrass variable
change; it does not assume a scheme isomorphism or an inverse law.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.GradedCoordinateConstruction

open AlgebraicGeometry CategoryTheory HomogeneousLocalization ScalingConstruction

universe u
variable {A : Type u} [CommRing A]
variable (W V : WeierstrassCurve A)
variable (e : CoordinateRing W ≃ₐ[A] CoordinateRing V)
variable (he : ∀ n a, a ∈ degree W n → e a ∈ degree V n)
variable (hei : ∀ n a, a ∈ degree V n → e.symm a ∈ degree W n)
variable (s : Fin 2 → CoordinateRing W) (t : Fin 2 → CoordinateRing V)
variable (hs : ∀ i, s i ∈ degree W 1) (ht : ∀ i, t i ∈ degree V 1)
variable (hmap : ∀ i, e (s i) = t i)
variable (hsource : Proj.basicOpen (degree W) (s 0) ⊔
  Proj.basicOpen (degree W) (s 1) = ⊤)
variable (htarget : Proj.basicOpen (degree V) (t 0) ⊔
  Proj.basicOpen (degree V) (t 1) = ⊤)

/-- The actual glued morphism induced by the coordinate equivalence. -/
def hom : projectiveScheme V ⟶ projectiveScheme W :=
  coverMap W V e.toRingEquiv.toRingHom he s t hs ht hmap htarget

/-- The actual glued morphism induced by its inverse. -/
def inv : projectiveScheme W ⟶ projectiveScheme V :=
  coverMap V W e.symm.toRingEquiv.toRingHom hei t s ht hs
    (fun i => by rw [← hmap i]; exact e.symm_apply_apply _) hsource

@[reassoc] theorem chart_hom (i : Fin 2) :
    chartι V (t i) (ht i) ≫ hom W V e he s t hs ht hmap htarget =
      Spec.map (CommRingCat.ofHom
        (scalingAwayEquiv W V e he hei (s i) (t i) (hmap i)).toRingHom) ≫
          chartι W (s i) (hs i) :=
  chartι_coverMap ..

@[reassoc] theorem chart_inv (i : Fin 2) :
    chartι W (s i) (hs i) ≫ inv W V e hei s t hs ht hmap hsource =
      Spec.map (CommRingCat.ofHom
        (scalingAwayEquiv W V e he hei (s i) (t i) (hmap i)).symm.toRingHom) ≫
          chartι V (t i) (ht i) :=
  chartι_coverMap ..

@[reassoc] theorem hom_inv_id :
    hom W V e he s t hs ht hmap htarget ≫
      inv W V e hei s t hs ht hmap hsource = 𝟙 _ := by
  apply (chartCover V t ht htarget).hom_ext
  intro i
  change chartι _ _ _ ≫
    (hom W V e he s t hs ht hmap htarget ≫
      inv W V e hei s t hs ht hmap hsource) = _
  rw [← Category.assoc, chart_hom W V e he hei, Category.assoc,
    chart_inv W V e he hei, ← Category.assoc]
  let a := scalingAwayEquiv W V e he hei (s i) (t i) (hmap i)
  change ((Scheme.Spec.mapIso a.toCommRingCatIso.op).hom ≫
    (Scheme.Spec.mapIso a.toCommRingCatIso.op).inv) ≫ _ = _
  simp only [Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  rfl

@[reassoc] theorem inv_hom_id :
    inv W V e hei s t hs ht hmap hsource ≫
      hom W V e he s t hs ht hmap htarget = 𝟙 _ := by
  apply (chartCover W s hs hsource).hom_ext
  intro i
  change chartι _ _ _ ≫
    (inv W V e hei s t hs ht hmap hsource ≫
      hom W V e he s t hs ht hmap htarget) = _
  rw [← Category.assoc, chart_inv W V e he hei, Category.assoc,
    chart_hom W V e he hei, ← Category.assoc]
  let a := scalingAwayEquiv W V e he hei (s i) (t i) (hmap i)
  change ((Scheme.Spec.mapIso a.toCommRingCatIso.op).inv ≫
    (Scheme.Spec.mapIso a.toCommRingCatIso.op).hom) ≫ _ = _
  simp only [Iso.inv_hom_id, Category.id_comp, Category.comp_id]
  rfl

/-- An isomorphism of the original constructed projective schemes. -/
def iso : projectiveScheme V ≅ projectiveScheme W where
  hom := hom W V e he s t hs ht hmap htarget
  inv := inv W V e hei s t hs ht hmap hsource
  hom_inv_id := hom_inv_id W V e he hei s t hs ht hmap hsource htarget
  inv_hom_id := inv_hom_id W V e he hei s t hs ht hmap hsource htarget

@[reassoc] theorem hom_over
    (hbase : ∀ a : A, e (quotientMap W (MvPolynomial.C a)) =
      quotientMap V (MvPolynomial.C a)) :
    (iso W V e he hei s t hs ht hmap hsource htarget).hom ≫
      structureMorphism W = structureMorphism V :=
  coverMap_over W V e.toRingEquiv.toRingHom he s t hs ht hmap htarget hbase

end VasiuICM.WeierstrassCubic.GradedCoordinateConstruction

#check VasiuICM.WeierstrassCubic.GradedCoordinateConstruction.iso
