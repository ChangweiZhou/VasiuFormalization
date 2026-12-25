import RequestProject.Foundations.FormallyEtaleColimit
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Etale

set_option backward.isDefEq.respectTransparency false

/-!
# Infinitesimal étaleness on the actual affine inverse limit

This is the affine-chart application of `FormallyEtaleColimit` to the actual
scheme limits in Va3 §3.2.3(2) and Lemma 6.2.3. The global section ring of the
affine limit is the actual colimit of the finite-stage section rings. The
structure maps make this an algebra colimit over the section ring of the
fixed base, so the proved unique square-zero lifting theorem applies.

The result is formal étaleness of the actual map on coordinate rings, without
finite presentation of the limit. It is not a claim of Mathlib `Etale` or
`Smooth` for an infinite-level projection.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.FormallyEtaleAffineLimit
universe u

/-- A nonempty algebra diagram whose underlying ring cocone is colimiting
is already colimiting as algebras. Scalar compatibility follows by testing
at one stage, rather than being imposed on the colimit map. -/
def isColimit_of_underlying
    {R : Type u} [CommRing R] {J : Type u} [SmallCategory J] [Nonempty J]
    (D : J ⥤ CommAlgCat.{u} R) (c : Cocone D)
    (hc : IsColimit ((forget₂ (CommAlgCat R) CommRingCat).mapCocone c)) :
    IsColimit c where
  desc s := CommAlgCat.ofHom
    { toRingHom := (hc.desc ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s)).hom
      commutes' r := by
        let j : J := Classical.arbitrary J
        have h := congrArg
          (fun z : CommRingCat.of (D.obj j) ⟶ CommRingCat.of s.pt =>
            z.hom (algebraMap R (D.obj j) r))
          (hc.fac ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s) j)
        change (hc.desc ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s)).hom
            ((c.ι.app j).hom (algebraMap R (D.obj j) r)) =
          (s.ι.app j).hom (algebraMap R (D.obj j) r) at h
        simpa only [AlgHom.commutes] using! h }
  fac s j := by
    apply CommAlgCat.hom_ext
    apply AlgHom.toRingHom_injective
    exact congrArg CommRingCat.Hom.hom
      (hc.fac ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s) j)
  uniq s a ha := by
    apply CommAlgCat.hom_ext
    apply AlgHom.toRingHom_injective
    have h := hc.uniq ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s)
      ((forget₂ (CommAlgCat R) CommRingCat).map a)
      (fun j => congrArg ((forget₂ (CommAlgCat R) CommRingCat).map) (ha j))
    exact congrArg CommRingCat.Hom.hom h

variable {Y : Scheme.{u}}

/-- Actual coordinate rings of schemes over `Y`, regarded as algebras under
its coordinate ring; all transition maps are the actual pullbacks. -/
def sectionsUnder : (Over Y)ᵒᵖ ⥤ Under Γ(Y, ⊤) where
  obj X := Under.mk X.unop.hom.appTop
  map {X Z} a := Under.homMk a.unop.left.appTop (by
    change X.unop.hom.appTop ≫ a.unop.left.appTop = Z.unop.hom.appTop
    rw [← Scheme.Hom.comp_appTop, Over.w])
  map_id X := by
    apply Under.UnderMorphism.ext
    simp
  map_comp a b := by
    apply Under.UnderMorphism.ext
    simp

/-- The coordinate-ring cocone attached to the actual limiting cone over
`Y`. Its base map is the actual limiting scheme structure map. -/
def sectionsCocone {J : Type u} [SmallCategory J]
    (D : J ⥤ Over Y) (c : Cone D) : Cocone (D.op ⋙ sectionsUnder) where
  pt := Under.mk c.pt.hom.appTop
  ι :=
    { app := fun i => Under.homMk (c.π.app i.unop).left.appTop (by
        change (D.obj i.unop).hom.appTop ≫ (c.π.app i.unop).left.appTop = c.pt.hom.appTop
        rw [← Scheme.Hom.comp_appTop, Over.w]
        rfl)
      naturality := by
        intro i j a
        apply Under.UnderMorphism.ext
        simp only [Functor.comp_map, Functor.op_map, sectionsUnder,
          Under.comp_right, Under.homMk_right, Functor.const_obj_map,
          Under.id_right]
        rw [← Scheme.Hom.comp_appTop]
        exact congrArg (fun f => f.left.appTop) (c.w a.unop) }

/-- A cofiltered limit of affine étale schemes over an affine base has a
formally étale map on its actual coordinate rings. No finite presentation of
the limiting morphism is assumed or concluded. -/
theorem formallyEtale_appTop_of_isLimit
    {J : Type u} [SmallCategory J] [IsCofiltered J]
    (D : J ⥤ Over Y) (c : Cone D) (hc : IsLimit c)
    [IsAffine Y] [∀ j, IsAffine (D.obj j).left] [∀ j, Etale (D.obj j).hom] :
    c.pt.hom.appTop.hom.FormallyEtale := by
  letI : Nonempty J := IsCofiltered.nonempty
  let e := commAlgCatEquivUnder Γ(Y, ⊤)
  let A := (D.op ⋙ sectionsUnder) ⋙ e.inverse
  let cc := e.inverse.mapCocone (sectionsCocone D c)
  have hring : IsColimit ((forget₂ (CommAlgCat Γ(Y, ⊤)) CommRingCat).mapCocone cc) := by
    let F := D ⋙ Over.forget Y
    haveI : ∀ j, IsAffine (F.obj j) := fun j => inferInstanceAs (IsAffine (D.obj j).left)
    haveI : ∀ j, IsAffine (F.op.obj j).unop := fun j =>
      inferInstanceAs (IsAffine (D.obj j.unop).left)
    have hF : IsLimit ((Over.forget Y).mapCone c) := isLimitOfPreserves _ hc
    exact isColimitOfPreserves Scheme.Γ hF.op
  have hcc : IsColimit cc := isColimit_of_underlying A cc hring
  haveI : ∀ j, Algebra.FormallyEtale Γ(Y, ⊤) (A.obj j) := fun j => by
    have ht : (D.obj j.unop).hom.appTop.hom.Etale :=
      (HasRingHomProperty.iff_of_isAffine (P := @Etale)
        (f := (show (D.obj j.unop).left ⟶ Y from (D.obj j.unop).hom))).mp
        (inferInstanceAs (Etale (D.obj j.unop).hom))
    letI : Algebra.Etale Γ(Y, ⊤) (A.obj j) := ht
    infer_instance
  exact FormallyEtaleColimit.formallyEtale_of_isColimit A cc hcc

end VasiuICM.FormallyEtaleAffineLimit
#print axioms VasiuICM.FormallyEtaleAffineLimit.formallyEtale_appTop_of_isLimit
