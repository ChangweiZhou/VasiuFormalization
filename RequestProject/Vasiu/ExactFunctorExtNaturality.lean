import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-! Exact functors preserve the native Yoneda product and the native SES
class, including its sign. No replacement class or kernel-only comparison.
Reconstruction from pinned Mathlib definitions. -/
noncomputable section
universe w w' v v' u u'
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Pretriangulated DerivedCategory
namespace VasiuICM
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [HasExt.{w} C] [HasExt.{w'} D]

lemma exactFunctor_mapExt_comp {X Y Z : C} {a b c : ℕ}
    (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) (h : a+b=c) :
    (α.comp β h).mapExactFunctor F =
      (α.mapExactFunctor F).comp (β.mapExactFunctor F) h := by
  letI : Localization.HasSmallLocalizedShiftedHom.{w'}
      (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) ℤ
      ((CochainComplex.singleFunctor D 0).obj (F.obj Y))
      ((F ⋙ CochainComplex.singleFunctor D 0).obj Z) :=
    (show HasExt.{w'} D from ‹HasExt.{w'} D›) (F.obj Y) (F.obj Z)
  letI : Localization.HasSmallLocalizedShiftedHom.{w'}
      (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) ℤ
      ((F ⋙ CochainComplex.singleFunctor D 0).obj X)
      ((CochainComplex.singleFunctor D 0).obj (F.obj Y)) :=
    (show HasExt.{w'} D from ‹HasExt.{w'} D›) (F.obj X) (F.obj Y)
  letI : Localization.HasSmallLocalizedShiftedHom.{w'}
      (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) ℤ
      ((F ⋙ CochainComplex.singleFunctor D 0).obj X)
      ((CochainComplex.singleFunctor D 0).obj (F.obj Z)) :=
    (show HasExt.{w'} D from ‹HasExt.{w'} D›) (F.obj X) (F.obj Z)
  unfold Ext.mapExactFunctor Ext.comp
  apply LocalizerMorphism.smallShiftedHomMap_comp

lemma exactFunctor_mapExt_mk₀ {X Y : C} (f : X ⟶ Y) :
    (Ext.mk₀ f).mapExactFunctor F = Ext.mk₀ (F.map f) := by
  unfold Ext.mapExactFunctor Ext.mk₀
  rw [LocalizerMorphism.smallShiftedHomMap_mk₀]
  congr 1
  let e := F.mapCochainComplexSingleFunctor 0
  change e.inv.app X ≫ ((CochainComplex.singleFunctor C 0) ⋙
    F.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ e.hom.app Y = _
  rw [← e.inv.naturality_assoc f]
  simp

/-- The comparison has exactly the native SES connecting sign. -/
lemma exactFunctor_mapExt_extClass {S : ShortComplex C} (hS : S.ShortExact) :
    hS.extClass.mapExactFunctor F = (hS.map_of_exact F).extClass := by
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  let G := F.mapDerivedCategory
  let e := F.mapDerivedCategorySingleFunctor 0
  let hT := hS.map_of_exact F
  let T := G.mapTriangle.obj hS.singleTriangle
  obtain ⟨c,hc₂,hc₃⟩ := complete_distinguished_triangle_morphism
    T hT.singleTriangle (G.map_distinguished _ hS.singleTriangle_distinguished)
    hT.singleTriangle_distinguished (e.hom.app S.X₁) (e.hom.app S.X₂)
    (by exact e.hom.naturality S.f)
  let d := (singleFunctor D 0).preimage (e.inv.app S.X₃ ≫ c)
  have hd : F.map S.g ≫ d = F.map S.g := by
    apply (singleFunctor D 0).map_injective
    rw [Functor.map_comp,Functor.map_preimage]
    have hn := e.inv.naturality S.g
    change (singleFunctor D 0).map (F.map S.g) ≫ e.inv.app S.X₃ =
      e.inv.app S.X₂ ≫ G.map ((singleFunctor C 0).map S.g) at hn
    change G.map ((singleFunctor C 0).map S.g) ≫ c =
      e.hom.app S.X₂ ≫ (singleFunctor D 0).map (F.map S.g) at hc₂
    rw [← Category.assoc,hn,Category.assoc,hc₂]
    simp
  haveI : Epi (F.map S.g) := hT.epi_g
  have hd' : d = 𝟙 _ := (cancel_epi (F.map S.g)).mp (by simpa using! hd)
  have hc : c = e.hom.app S.X₃ := by
    have hh := congrArg ((singleFunctor D 0).map) hd'
    simp only [d,Functor.map_preimage,Functor.map_id] at hh
    apply (cancel_epi (e.inv.app S.X₃)).mp
    simpa using! hh
  apply Ext.ext
  rw [Ext.mapExactFunctor_hom,hS.extClass_hom,ShortComplex.ShortExact.extClass_hom]
  have hh := congrArg (fun k => e.inv.app S.X₃ ≫ k) hc₃
  rw [hc] at hh
  change e.inv.app S.X₃ ≫ (ShiftedHom.map hS.singleδ G) ≫
    (e.hom.app S.X₁)⟦(1 : ℤ)⟧' = hT.singleδ
  simpa only [T,Functor.mapTriangle_obj,ShortComplex.ShortExact.singleTriangle,
    Triangle.mk_mor₃,Category.assoc,Iso.inv_hom_id_app_assoc,ShiftedHom.map] using! hh

end VasiuICM

#print axioms VasiuICM.exactFunctor_mapExt_comp
#print axioms VasiuICM.exactFunctor_mapExt_mk₀
#print axioms VasiuICM.exactFunctor_mapExt_extClass
