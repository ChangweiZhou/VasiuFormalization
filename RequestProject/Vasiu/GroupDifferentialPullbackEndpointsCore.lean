import RequestProject.Vasiu.GroupDifferentialPullbackCoherence

/-! Compact endpoint forms of the canonical pullback-square coherence. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.ModulePullbackCoherence
open Scheme.Modules
variable {X Y Z P Q : Scheme.{u}}

/-- The twofold pullback comparison with its prescribed composite endpoint. -/
def endpoint (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) (M : Z.Modules) :
    (pullback f).obj ((pullback g).obj M) ≅ (pullback k).obj M :=
  (pullbackComp f g).app M ≪≫ (pullbackCongr h).app M

/-- The actual canonical comparison attached to a commuting square. -/
def square (e : X ⟶ P) (t : P ⟶ Q) (h : X ⟶ Y) (d : Y ⟶ Q)
    (he : e ≫ t = h ≫ d) (M : Q.Modules) :
    (pullback e).obj ((pullback t).obj M) ≅
      (pullback h).obj ((pullback d).obj M) :=
  (pullbackComp e t).app M ≪≫ (pullbackCongr he).app M ≪≫
    ((pullbackComp h d).app M).symm

/-- Equality of the two endpoint transports around a commuting square. -/
theorem square_endpoints (e : X ⟶ P) (t : P ⟶ Q)
    (h : X ⟶ Y) (d : Y ⟶ Q) (p : Q ⟶ Z) (q : P ⟶ Z)
    (a : Y ⟶ Z) (b : X ⟶ Z)
    (he : e ≫ t = h ≫ d) (ht : t ≫ p = q)
    (ha : d ≫ p = a) (hb : e ≫ q = b) (hab : h ≫ a = b)
    (M : Z.Modules) :
    (pullback e).mapIso (endpoint t p q ht M) ≪≫ endpoint e q b hb M =
    square e t h d he ((pullback p).obj M) ≪≫
      (pullback h).mapIso (endpoint d p a ha M) ≪≫ endpoint h a b hab M := by
  apply Iso.ext
  simp only [endpoint, square, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, Iso.app_inv, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((pullback e).map ((pullbackCongr ht).hom.app M)),
    comp_congr_right e ht M]
  rw [← Category.assoc ((pullback h).map ((pullbackCongr ha).hom.app M)),
    comp_congr_right h ha M]
  simp only [Category.assoc]
  rw [comp_assoc_assoc e t p M, comp_assoc_assoc h d p M]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc ((pullbackCongr he).hom.app ((pullback p).obj M)),
    comp_congr_left p he M]
  simp only [Category.assoc, congr_trans]


end VasiuICM.ModulePullbackCoherence

#print axioms VasiuICM.ModulePullbackCoherence.square_endpoints
