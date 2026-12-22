import Mathlib.AlgebraicGeometry.Pullbacks

/-! Scheme-only wrapper of Mathlib pullback.map_isIso. No group records,
named-model carrier conversions, or new pullback construction. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.SchemeOverlap

 def pullbackIso {X Y T T' : Scheme.{u}} (f : X ⟶ T) (g : Y ⟶ T)
    (e : X ≅ Y) (he : e.hom ≫ g = f) (c : T' ⟶ T) :
    pullback f c ≅ pullback g c :=
  asIso (pullback.map f c g c e.hom (𝟙 T') (𝟙 T)
    (by simpa using! he.symm) (by simp))

@[reassoc] theorem pullbackIso_hom_fst {X Y T T' : Scheme.{u}}
    (f : X ⟶ T) (g : Y ⟶ T) (e : X ≅ Y) (he : e.hom ≫ g = f)
    (c : T' ⟶ T) :
    (pullbackIso f g e he c).hom ≫ pullback.fst g c = pullback.fst f c ≫ e.hom := by
  simp [pullbackIso, pullback.map]

@[reassoc] theorem pullbackIso_hom_snd {X Y T T' : Scheme.{u}}
    (f : X ⟶ T) (g : Y ⟶ T) (e : X ≅ Y) (he : e.hom ≫ g = f)
    (c : T' ⟶ T) :
    (pullbackIso f g e he c).hom ≫ pullback.snd g c = pullback.snd f c := by
  simp [pullbackIso, pullback.map]

 theorem lift_hom_readback {W X Y T T' : Scheme.{u}}
    (f : X ⟶ T) (g : Y ⟶ T) (e : X ≅ Y) (he : e.hom ≫ g = f)
    (c : T' ⟶ T) (qX : W ⟶ X) (qY : W ⟶ Y) (a : W ⟶ T')
    (hX : qX ≫ f = a ≫ c) (hY : qY ≫ g = a ≫ c)
    (hq : qX ≫ e.hom = qY) :
    pullback.lift qX a hX ≫ (pullbackIso f g e he c).hom = pullback.lift qY a hY := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackIso_hom_fst, ← Category.assoc,
      pullback.lift_fst, hq, pullback.lift_fst]
  · rw [Category.assoc, pullbackIso_hom_snd, pullback.lift_snd, pullback.lift_snd]

 theorem lift_inv_readback {W X Y T T' : Scheme.{u}}
    (f : X ⟶ T) (g : Y ⟶ T) (e : X ≅ Y) (he : e.hom ≫ g = f)
    (c : T' ⟶ T) (qX : W ⟶ X) (qY : W ⟶ Y) (a : W ⟶ T')
    (hX : qX ≫ f = a ≫ c) (hY : qY ≫ g = a ≫ c)
    (hq : qX ≫ e.hom = qY) :
    pullback.lift qY a hY ≫ (pullbackIso f g e he c).inv = pullback.lift qX a hX := by
  rw [← lift_hom_readback f g e he c qX qY a hX hY hq,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end VasiuICM.SchemeOverlap
#print axioms VasiuICM.SchemeOverlap.pullbackIso
#print axioms VasiuICM.SchemeOverlap.lift_hom_readback
#print axioms VasiuICM.SchemeOverlap.lift_inv_readback
