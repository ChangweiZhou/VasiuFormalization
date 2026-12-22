import RequestProject.Vasiu.MarkedCartesianComparisonUnique
import RequestProject.Vasiu.OriginalCartesianMapRestriction
import RequestProject.Vasiu.SectionBaseChangeCongrIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original local marked Cartesian maps agree on every actual spectral
base overlap. Neither overlap comparison nor equality of maps is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic

theorem originalMarkedCartesian_overlap
    {R B : Type u} [CommRing R] [CommRing B]
    {X S T U : Scheme.{u}} (p : X ⟶ S) (a : T ⟶ S) (b : U ⟶ S)
    (M : MarkedPresentation R) (t : T ⟶ Spec (.of R)) (v : U ⟶ Spec (.of R))
    (f : pullback p a ⟶ projectiveScheme M.curve)
    (g : pullback p b ⟶ projectiveScheme M.curve)
    (Hf : IsPullback f (pullback.snd p a) (structureMorphism M.curve) t)
    (Hg : IsPullback g (pullback.snd p b) (structureMorphism M.curve) v)
    (s0 s1 s2 : S ⟶ X)
    (hs0 : s0 ≫ p = 𝟙 _) (hs1 : s1 ≫ p = 𝟙 _) (hs2 : s2 ≫ p = 𝟙 _)
    (hf0 : sectionBaseChangeLift p s0 hs0 a ≫ f = t ≫ yOriginSection M.curve)
    (hg0 : sectionBaseChangeLift p s0 hs0 b ≫ g = v ≫ yOriginSection M.curve)
    (hf1 : sectionBaseChangeLift p s1 hs1 a ≫ f = t ≫ M.firstSection)
    (hg1 : sectionBaseChangeLift p s1 hs1 b ≫ g = v ≫ M.firstSection)
    (hf2 : sectionBaseChangeLift p s2 hs2 a ≫ f = t ≫ M.secondSection)
    (hg2 : sectionBaseChangeLift p s2 hs2 b ≫ g = v ≫ M.secondSection)
    (k : Spec (.of B) ⟶ T) (l : Spec (.of B) ⟶ U)
    (hbase : k ≫ a = l ≫ b) (rho : R →+* B)
    (ht : k ≫ t = Spec.map (CommRingCat.ofHom rho))
    (hv : l ≫ v = Spec.map (CommRingCat.ofHom rho)) :
    originalCartesianMapRestriction p a k f =
      (sectionBaseChangeCongrIso p hbase).hom ≫ originalCartesianMapRestriction p b l g := by
  let F := originalCartesianMapRestriction p a k f
  let G := (sectionBaseChangeCongrIso p hbase).hom ≫ originalCartesianMapRestriction p b l g
  have HF : IsPullback F (pullback.snd p (k ≫ a)) (structureMorphism M.curve)
      (Spec.map (CommRingCat.ofHom rho)) := by
    simpa only [ht] using! originalCartesianMapRestriction_isPullback p a k f _ t Hf
  have HG0 : IsPullback (originalCartesianMapRestriction p b l g)
      (pullback.snd p (l ≫ b)) (structureMorphism M.curve)
      (Spec.map (CommRingCat.ofHom rho)) := by
    simpa only [hv] using! originalCartesianMapRestriction_isPullback p b l g _ v Hg
  have HG : IsPullback G (pullback.snd p (k ≫ a)) (structureMorphism M.curve)
      (Spec.map (CommRingCat.ofHom rho)) := by
    apply HG0.of_iso' (sectionBaseChangeCongrIso p hbase) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simp only [Iso.refl_hom,Category.comp_id,G]
    · simpa only [Iso.refl_hom,Category.comp_id] using! sectionBaseChangeCongrIso_over p hbase
    · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
    · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
  have hF (s : S ⟶ X) (hs : s ≫ p = 𝟙 _) (z : Spec (.of R) ⟶ projectiveScheme M.curve)
      (hz : sectionBaseChangeLift p s hs a ≫ f = t ≫ z) :
      sectionBaseChangeLift p s hs (k ≫ a) ≫ F = Spec.map (CommRingCat.ofHom rho) ≫ z := by
    have h := originalCartesianMapRestriction_section p a k f s hs (t ≫ z) hz
    simpa only [← Category.assoc,ht] using! h
  have hG (s : S ⟶ X) (hs : s ≫ p = 𝟙 _) (z : Spec (.of R) ⟶ projectiveScheme M.curve)
      (hz : sectionBaseChangeLift p s hs b ≫ g = v ≫ z) :
      sectionBaseChangeLift p s hs (k ≫ a) ≫ G = Spec.map (CommRingCat.ofHom rho) ≫ z := by
    dsimp only [G]
    rw [← Category.assoc,sectionBaseChangeCongrIso_section]
    have h := originalCartesianMapRestriction_section p b l g s hs (v ≫ z) hz
    simpa only [← Category.assoc,hv] using! h
  exact markedCartesianComparison_unique M rho (pullback.snd p (k ≫ a)) F HF G HG
    (sectionBaseChangeLift p s0 hs0 (k ≫ a))
    (sectionBaseChangeLift p s1 hs1 (k ≫ a))
    (sectionBaseChangeLift p s2 hs2 (k ≫ a))
    (sectionBaseChangeLift_snd p s0 hs0 _) (sectionBaseChangeLift_snd p s1 hs1 _)
    (sectionBaseChangeLift_snd p s2 hs2 _)
    (hF s0 hs0 _ hf0) (hG s0 hs0 _ hg0) (hF s1 hs1 _ hf1) (hG s1 hs1 _ hg1)
    (hF s2 hs2 _ hf2) (hG s2 hs2 _ hg2)

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalMarkedCartesian_overlap
