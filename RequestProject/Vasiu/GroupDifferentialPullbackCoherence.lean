import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Canonical pullback coherence for evaluating the actual group differential
comparison. These lemmas only express the existing module pseudofunctor laws. -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.ModulePullbackCoherence
open Scheme.Modules
variable {X Y Z T : Scheme.{u}}

theorem congr_trans {f g h : X ⟶ Y} (e : f = g) (e' : g = h) (M : Y.Modules) :
    (pullbackCongr e).hom.app M ≫ (pullbackCongr e').hom.app M =
      (pullbackCongr (e.trans e')).hom.app M := by
  subst g; subst h
  simp [pullbackCongr]

theorem comp_congr_left {f f' : X ⟶ Y} (g : Y ⟶ Z)
    (e : f = f') (M : Z.Modules) :
    (pullbackCongr e).hom.app ((pullback g).obj M) ≫
      (pullbackComp f' g).hom.app M =
    (pullbackComp f g).hom.app M ≫
      (pullbackCongr (congrArg (fun k => k ≫ g) e)).hom.app M := by
  subst f'
  simp [pullbackCongr]

theorem comp_congr_right (f : X ⟶ Y) {g g' : Y ⟶ Z}
    (e : g = g') (M : Z.Modules) :
    (pullback f).map ((pullbackCongr e).hom.app M) ≫
      (pullbackComp f g').hom.app M =
    (pullbackComp f g).hom.app M ≫
      (pullbackCongr (congrArg (fun k => f ≫ k) e)).hom.app M := by
  subst g'
  simp [pullbackCongr]

/-- The forward threefold comparison, including the actual associativity
transport between the two composite scheme morphisms. -/
@[reassoc]
theorem comp_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) (M : T.Modules) :
    (pullback f).map ((pullbackComp g h).hom.app M) ≫
      (pullbackComp f (g ≫ h)).hom.app M =
    (pullbackComp f g).hom.app ((pullback h).obj M) ≫
      (pullbackComp (f ≫ g) h).hom.app M ≫
      (pullbackCongr (Category.assoc f g h)).hom.app M := by
  have hp :
      (pullbackComp f (g ≫ h)).inv.app M ≫
        (pullback f).map ((pullbackComp g h).inv.app M) ≫
        (pullbackComp f g).hom.app ((pullback h).obj M) ≫
        (pullbackComp (f ≫ g) h).hom.app M =
      (pullbackCongr (Category.assoc f g h).symm).hom.app M := by
    simpa [NatTrans.comp_app, pullbackCongr] using!
      NatTrans.congr_app (pseudofunctor_associativity f g h) M
  apply (cancel_epi ((pullbackComp f (g ≫ h)).inv.app M ≫
    (pullback f).map ((pullbackComp g h).inv.app M))).1
  calc
    _ = 𝟙 _ := by
      simp only [Category.assoc]
      rw [← Category.assoc ((pullback f).map ((pullbackComp g h).inv.app M)),
        ← (pullback f).map_comp, Iso.inv_hom_id_app, (pullback f).map_id,
        Category.id_comp, Iso.inv_hom_id_app]
    _ = (pullbackCongr (Category.assoc f g h).symm).hom.app M ≫
        (pullbackCongr (Category.assoc f g h)).hom.app M := by
      simp [pullbackCongr]
    _ = _ := by rw [← hp]; simp only [Category.assoc]

/-- Pasting a commutative square before pulling back a module is coherent
with the two canonical threefold pullback comparisons. -/
theorem square_comp {P Q : Scheme.{u}} (e : X ⟶ P) (t : P ⟶ Q)
    (h : X ⟶ Y) (d : Y ⟶ Q) (p : Q ⟶ Z)
    (he : e ≫ t = h ≫ d) (M : Z.Modules) :
    (pullback e).map ((pullbackComp t p).hom.app M) ≫
      (pullbackComp e (t ≫ p)).hom.app M ≫
      (pullbackCongr (by rw [← Category.assoc, he, Category.assoc] :
        e ≫ (t ≫ p) = h ≫ (d ≫ p))).hom.app M =
    (pullbackComp e t).hom.app ((pullback p).obj M) ≫
      (pullbackCongr he).hom.app ((pullback p).obj M) ≫
      (pullbackComp h d).inv.app ((pullback p).obj M) ≫
      (pullback h).map ((pullbackComp d p).hom.app M) ≫
      (pullbackComp h (d ≫ p)).hom.app M := by
  rw [comp_assoc_assoc e t p M, comp_assoc h d p M]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc ((pullbackCongr he).hom.app ((pullback p).obj M)),
    comp_congr_left p he M]
  simp only [Category.assoc, congr_trans]

end VasiuICM.ModulePullbackCoherence

#print axioms VasiuICM.ModulePullbackCoherence.comp_assoc


#print axioms VasiuICM.ModulePullbackCoherence.square_comp
