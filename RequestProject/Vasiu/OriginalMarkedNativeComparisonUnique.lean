import RequestProject.Vasiu.MarkedNativeIsoUniqueness

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Any two actual comparisons of the same original marked carrier with the
same native marked model coincide. The source need not be a native model. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic

theorem markedNativeComparison_unique
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (s0 s1 s2 : Spec (.of R) ⟶ X)
    (M : MarkedPresentation R) (e f : X ≅ projectiveScheme M.curve)
    (he : e.hom ≫ structureMorphism M.curve = p)
    (hf : f.hom ≫ structureMorphism M.curve = p)
    (he0 : s0 ≫ e.hom = yOriginSection M.curve)
    (hf0 : s0 ≫ f.hom = yOriginSection M.curve)
    (he1 : s1 ≫ e.hom = M.firstSection)
    (hf1 : s1 ≫ f.hom = M.firstSection)
    (he2 : s2 ≫ e.hom = M.secondSection)
    (hf2 : s2 ≫ f.hom = M.secondSection) : e = f := by
  let c := e.symm ≪≫ f
  have hc : c.hom ≫ structureMorphism M.curve = structureMorphism M.curve := by
    dsimp only [c,Iso.trans_hom,Iso.symm_hom]
    rw [Category.assoc,hf,← he,e.inv_hom_id_assoc]
  have hs (s : Spec (.of R) ⟶ X) (t : Spec (.of R) ⟶ projectiveScheme M.curve)
      (he' : s ≫ e.hom = t) (hf' : s ≫ f.hom = t) : t ≫ c.hom = t := by
    dsimp only [c,Iso.trans_hom,Iso.symm_hom]
    rw [← he',Category.assoc,e.hom_inv_id_assoc]
    exact hf'.trans he'.symm
  have hcid : c = Iso.refl _ := MarkedPresentation.marked_projectiveIso_unique M M c (Iso.refl _)
    (hs s0 _ he0 hf0) hc (hs s1 _ he1 hf1) (hs s2 _ he2 hf2)
    (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
  apply Iso.ext
  have hhom := congrArg Iso.hom hcid
  have hpost := congrArg (fun k => e.hom ≫ k) hhom
  simpa only [c,Iso.trans_hom,Iso.symm_hom,Iso.refl_hom,
    Iso.hom_inv_id_assoc,Category.comp_id] using hpost.symm

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedNativeComparison_unique
