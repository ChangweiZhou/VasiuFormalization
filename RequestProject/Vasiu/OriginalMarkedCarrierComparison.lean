import RequestProject.Vasiu.OriginalGroundMarkedUniversalIsoUnique

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Marked comparisons between actual original carriers, without equation
choices or a replacement moduli problem. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
variable {T : Type} [CommRing T]
variable (A B : AbelianSchemeCore (Spec (CommRingCat.of T)))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) A.hom)
    (P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) B.hom)

def OriginalMarkedCarrierComparison (e : A.carrier ≅ B.carrier) : Prop :=
  e.hom ≫ B.hom = A.hom ∧ A.one ≫ e.hom = B.one ∧
  P.val ≫ e.hom = P'.val ∧ Q.val ≫ e.hom = Q'.val

theorem originalGroundMarkedUniversalComparison_comp
    (R0 : Type) [CommRing R0] [Algebra R0 T]
    (F : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of
      (StandardModularIntegralLevelThree.CoordinateRing R0)))
    (e : A.carrier ≅ B.carrier)
    (he : OriginalMarkedCarrierComparison A B P Q P' Q' e)
    (d : B.carrier ≅ pullback
      (WeierstrassCubic.structureMorphism (StandardModularIntegralLevelThree.universalCurve R0)) F)
    (hd : OriginalGroundMarkedUniversalComparison R0 B P' Q' F d) :
    OriginalGroundMarkedUniversalComparison R0 A P Q F (e ≪≫ d) := by
  rcases he with ⟨he,h0,hP,hQ⟩
  rcases hd with ⟨hd,d0,dP,dQ⟩
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Iso.trans_hom,Category.assoc,hd] using! he
  · simpa only [Iso.trans_hom,← Category.assoc,h0] using! d0
  · simpa only [Iso.trans_hom,← Category.assoc,hP] using! dP
  · simpa only [Iso.trans_hom,← Category.assoc,hQ] using! dQ

theorem existsUnique_markedCarrierIso_of_universalComparisons
    (R0 : Type) [CommRing R0] [Algebra R0 T]
    (F : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of
      (StandardModularIntegralLevelThree.CoordinateRing R0)))
    (a : A.carrier ≅ pullback
      (WeierstrassCubic.structureMorphism (StandardModularIntegralLevelThree.universalCurve R0)) F)
    (b : B.carrier ≅ pullback
      (WeierstrassCubic.structureMorphism (StandardModularIntegralLevelThree.universalCurve R0)) F)
    (ha : OriginalGroundMarkedUniversalComparison R0 A P Q F a)
    (hb : OriginalGroundMarkedUniversalComparison R0 B P' Q' F b) :
    ∃! e : A.carrier ≅ B.carrier, OriginalMarkedCarrierComparison A B P Q P' Q' e := by
  let e := a ≪≫ b.symm
  have he : OriginalMarkedCarrierComparison A B P Q P' Q' e := by
    rcases ha with ⟨ha,a0,aP,aQ⟩
    rcases hb with ⟨hb,b0,bP,bQ⟩
    refine ⟨?_,?_,?_,?_⟩
    · have hi : b.inv ≫ B.hom = pullback.snd _ F := by
        rw [← hb, Iso.inv_hom_id_assoc]
      simpa only [e,Iso.trans_hom,Iso.symm_hom,Category.assoc,hi] using! ha
    · apply (cancel_mono b.hom).1
      simpa only [e,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
        using a0.trans b0.symm
    · apply (cancel_mono b.hom).1
      simpa only [e,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
        using aP.trans bP.symm
    · apply (cancel_mono b.hom).1
      simpa only [e,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
        using aQ.trans bQ.symm
  refine ⟨e,he,?_⟩
  intro d hd
  have hd' := originalGroundMarkedUniversalComparison_comp A B P Q P' Q' R0 F d hd b hb
  have he' := originalGroundMarkedUniversalComparison_comp A B P Q P' Q' R0 F e he b hb
  have h := originalGroundMarkedUniversalComparison_iso_unique R0 A P Q F
    (d ≪≫ b) (e ≪≫ b) hd' he'
  apply Iso.ext
  apply (cancel_mono b.hom).1
  exact congrArg (fun z => z.hom) h

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalGroundMarkedUniversalComparison_comp
#print axioms VasiuICM.AbelianSchemeCore.existsUnique_markedCarrierIso_of_universalComparisons
