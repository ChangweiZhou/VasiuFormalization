import RequestProject.Vasiu.NativeGroupObjectIsoBasisTransport

/-! Literal native section transport under composition of group isomorphisms. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H K : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable (e : Grp.mk G.overObj ≅ Grp.mk H.overObj)
variable (f : Grp.mk H.overObj ≅ Grp.mk K.overObj)

theorem groupObjectIsoSection_trans {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (P : SchemeHomOver t G.hom) :
    G.groupObjectIsoSection K (e ≪≫ f) t P =
      H.groupObjectIsoSection K f t (G.groupObjectIsoSection H e t P) := by
  apply Subtype.ext
  change P.val ≫ (e.hom.hom.hom.left ≫ f.hom.hom.hom.left) =
    (P.val ≫ e.hom.hom.hom.left) ≫ f.hom.hom.hom.left
  exact (Category.assoc _ _ _).symm

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.groupObjectIsoSection_trans
