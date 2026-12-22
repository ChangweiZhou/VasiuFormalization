import RequestProject.Vasiu.OriginalNativeCoefficientRestrictionSections
import RequestProject.Vasiu.SectionBaseChangeCongrIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual overlap comparison of two native models of the SAME original
family. The overlap base equality comes from the genuine base pullback;
origin and every original section are retained by the constructed iso. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic

theorem exists_originalNativeCoefficientOverlapIso
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    {R1 R2 B : Type u} [CommRing R1] [CommRing R2] [CommRing B]
    (a : Spec (CommRingCat.of R1) ⟶ S) (b : Spec (CommRingCat.of R2) ⟶ S)
    (W : WeierstrassCurve R1) (V : WeierstrassCurve R2)
    (eW : (A.baseChange a).carrier ≅ projectiveScheme W)
    (eV : (A.baseChange b).carrier ≅ projectiveScheme V)
    (heW : eW.hom ≫ structureMorphism W = (A.baseChange a).hom)
    (heV : eV.hom ≫ structureMorphism V = (A.baseChange b).hom)
    (hOW : (A.baseChange a).one ≫ eW.hom = yOriginSection W)
    (hOV : (A.baseChange b).one ≫ eV.hom = yOriginSection V)
    (f : R1 →+* B) (g : R2 →+* B)
    (hbase : Spec.map (CommRingCat.ofHom f) ≫ a = Spec.map (CommRingCat.ofHom g) ≫ b) :
    ∃ E : projectiveScheme (V.map g) ≅ projectiveScheme (W.map f),
      E.hom ≫ structureMorphism (W.map f) = structureMorphism (V.map g) ∧
      yOriginSection (V.map g) ≫ E.hom = yOriginSection (W.map f) ∧
      ∀ (s : S ⟶ A.carrier) (hs : s ≫ A.hom = 𝟙 S)
        (tW : Spec (CommRingCat.of B) ⟶ projectiveScheme (W.map f))
        (tV : Spec (CommRingCat.of B) ⟶ projectiveScheme (V.map g)),
        sectionBaseChangeLift A.hom s hs (Spec.map (CommRingCat.ofHom f) ≫ a) ≫
          (A.originalNativeCoefficientModelRestrictionIso a W eW heW f).hom = tW →
        sectionBaseChangeLift A.hom s hs (Spec.map (CommRingCat.ofHom g) ≫ b) ≫
          (A.originalNativeCoefficientModelRestrictionIso b V eV heV g).hom = tV →
        tV ≫ E.hom = tW := by
  let EW := A.originalNativeCoefficientModelRestrictionIso a W eW heW f
  let EV := A.originalNativeCoefficientModelRestrictionIso b V eV heV g
  let c := sectionBaseChangeCongrIso A.hom hbase
  let E := EV.symm ≪≫ c.symm ≪≫ EW
  have hEW : EW.hom ≫ structureMorphism (W.map f) =
      (A.baseChange (Spec.map (CommRingCat.ofHom f) ≫ a)).hom :=
    A.originalNativeCoefficientModelRestrictionIso_over a W eW heW f
  have hEV : EV.hom ≫ structureMorphism (V.map g) =
      (A.baseChange (Spec.map (CommRingCat.ofHom g) ≫ b)).hom :=
    A.originalNativeCoefficientModelRestrictionIso_over b V eV heV g
  have hc : c.hom ≫ (A.baseChange (Spec.map (CommRingCat.ofHom g) ≫ b)).hom =
      (A.baseChange (Spec.map (CommRingCat.ofHom f) ≫ a)).hom :=
    sectionBaseChangeCongrIso_over A.hom hbase
  have hc' : c.inv ≫ (A.baseChange (Spec.map (CommRingCat.ofHom f) ≫ a)).hom =
      (A.baseChange (Spec.map (CommRingCat.ofHom g) ≫ b)).hom := by
    rw [← hc,c.inv_hom_id_assoc]
  have hEV' : EV.inv ≫ (A.baseChange (Spec.map (CommRingCat.ofHom g) ≫ b)).hom =
      structureMorphism (V.map g) := by
    rw [← hEV,EV.inv_hom_id_assoc]
  have hsections (s : S ⟶ A.carrier) (hs : s ≫ A.hom = 𝟙 S)
      (tW : Spec (CommRingCat.of B) ⟶ projectiveScheme (W.map f))
      (tV : Spec (CommRingCat.of B) ⟶ projectiveScheme (V.map g))
      (hW : sectionBaseChangeLift A.hom s hs (Spec.map (CommRingCat.ofHom f) ≫ a) ≫ EW.hom = tW)
      (hV : sectionBaseChangeLift A.hom s hs (Spec.map (CommRingCat.ofHom g) ≫ b) ≫ EV.hom = tV) :
      tV ≫ E.hom = tW := by
    have hcs : sectionBaseChangeLift A.hom s hs (Spec.map (CommRingCat.ofHom f) ≫ a) ≫ c.hom =
        sectionBaseChangeLift A.hom s hs (Spec.map (CommRingCat.ofHom g) ≫ b) :=
      sectionBaseChangeCongrIso_section A.hom hbase s hs
    dsimp only [E,Iso.trans_hom,Iso.symm_hom]
    rw [← hV,Category.assoc,EV.hom_inv_id_assoc,← hcs]
    simp only [Category.assoc,c.hom_inv_id_assoc]
    exact hW
  refine ⟨E,?_,?_,hsections⟩
  · dsimp only [E,Iso.trans_hom,Iso.symm_hom]
    rw [Category.assoc,Category.assoc,hEW,hc',hEV']
  · apply hsections A.one A.one_hom
    · rw [sectionBaseChangeLift_originalOne]
      exact A.originalNativeCoefficientModelRestrictionIso_origin a W eW heW f hOW
    · rw [sectionBaseChangeLift_originalOne]
      exact A.originalNativeCoefficientModelRestrictionIso_origin b V eV heV g hOV

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_originalNativeCoefficientOverlapIso
