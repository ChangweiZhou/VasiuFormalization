import RequestProject.Vasiu.GroupDifferentialPullbackEndpoints

/-! Pullback-square coherence with prescribed endpoint presentations. -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.ModulePullbackCoherence
open Scheme.Modules
variable {X Y Z P Q : Scheme.{u}}

theorem endpoint_comp (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    endpoint f g (f ≫ g) rfl M = (pullbackComp f g).app M := by
  apply Iso.ext
  simp only [endpoint, Iso.trans_hom, pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Iso.app_hom, Category.comp_id]

theorem square_endpoint_transport_presented
    (e : X ⟶ P) (t : P ⟶ Q) (h : X ⟶ Y) (d : Y ⟶ Q)
    (p : Q ⟶ Z) (q : P ⟶ Z) (a : Y ⟶ Z) (b : X ⟶ Z)
    (he : e ≫ t = h ≫ d) (ht : t ≫ p = q)
    (ha : d ≫ p = a) (hb : e ≫ q = b) (hab : h ≫ a = b)
    (M : Z.Modules)
    (S : (pullback e).obj ((pullback q).obj M) ≅
      (pullback h).obj ((pullback d).obj ((pullback p).obj M)))
    (A : (pullback d).obj ((pullback p).obj M) ≅ (pullback a).obj M)
    (H : (pullback h).obj ((pullback a).obj M) ≅ (pullback b).obj M)
    (B : (pullback e).obj ((pullback q).obj M) ≅ (pullback b).obj M)
    (hS : S = ((pullback e).mapIso (endpoint t p q ht M)).symm ≪≫
      square e t h d he ((pullback p).obj M))
    (hA : A = endpoint d p a ha M)
    (hH : H = endpoint h a b hab M)
    (hB : B = endpoint e q b hb M) :
    S ≪≫ (pullback h).mapIso A ≪≫ H = B := by
  subst S A H B
  simpa only [Iso.trans_assoc] using!
    square_endpoint_transport e t h d p q a b he ht ha hb hab M

end VasiuICM.ModulePullbackCoherence

#print axioms VasiuICM.ModulePullbackCoherence.square_endpoint_transport_presented
