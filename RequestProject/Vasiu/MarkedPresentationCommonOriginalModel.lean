import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodMarked

/-! Two marked native presentations of the same original family determine
admissible equivalence. The actual overlap iso is constructed, not supplied.
This is the direct receiver for restrictions of original local models. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
open WeierstrassCubic
variable {R : Type u} [CommRing R]

theorem isEquivalent_of_common_original_model (P Q : MarkedPresentation R)
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R))
    (s0 s1 s2 : Spec (CommRingCat.of R) ⟶ X)
    (eP : X ≅ projectiveScheme P.curve) (eQ : X ≅ projectiveScheme Q.curve)
    (heP : eP.hom ≫ structureMorphism P.curve = p)
    (heQ : eQ.hom ≫ structureMorphism Q.curve = p)
    (h0P : s0 ≫ eP.hom = yOriginSection P.curve)
    (h0Q : s0 ≫ eQ.hom = yOriginSection Q.curve)
    (h1P : s1 ≫ eP.hom = P.firstSection)
    (h1Q : s1 ≫ eQ.hom = Q.firstSection)
    (h2P : s2 ≫ eP.hom = P.secondSection)
    (h2Q : s2 ≫ eQ.hom = Q.secondSection) : IsEquivalent P Q := by
  let e : projectiveScheme Q.curve ≅ projectiveScheme P.curve := eQ.symm ≪≫ eP
  have hs (s : Spec (CommRingCat.of R) ⟶ X)
      (tP : Spec (CommRingCat.of R) ⟶ projectiveScheme P.curve)
      (tQ : Spec (CommRingCat.of R) ⟶ projectiveScheme Q.curve)
      (hP : s ≫ eP.hom = tP) (hQ : s ≫ eQ.hom = tQ) : tQ ≫ e.hom = tP := by
    dsimp only [e,Iso.trans_hom,Iso.symm_hom]
    rw [← hQ,Category.assoc,eQ.hom_inv_id_assoc]
    exact hP
  refine isEquivalent_of_marked_projectiveIso P Q e
    (hs s0 _ _ h0P h0Q) ?_ (hs s1 _ _ h1P h1Q) (hs s2 _ _ h2P h2Q)
  dsimp only [e,Iso.trans_hom,Iso.symm_hom]
  rw [Category.assoc,heP,← heQ,eQ.inv_hom_id_assoc]

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.isEquivalent_of_common_original_model
