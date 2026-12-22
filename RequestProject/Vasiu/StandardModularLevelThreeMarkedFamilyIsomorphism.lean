import RequestProject.Vasiu.StandardModularLevelThreeMarkedProjectiveChange
import RequestProject.Vasiu.StandardModularLevelThreeUniversalMarkedFamily
import RequestProject.Vasiu.WeierstrassCubicProjectiveBaseChange

/-! # The original marked classifier yields an actual family pullback

The unique classifying algebra map and marked variable change now have an
actual projective-scheme realization. The constructed isomorphism preserves
both ordered sections, and the induced square with the original universal
family is cartesian. This does not assert uniqueness among arbitrary scheme
isomorphisms, group-law compatibility, or local presentations of families.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory WeierstrassCubic

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]

/-- Every globally coordinate-marked equation has an actual marked projective
comparison with the original universal family, retaining its unique classifier. -/
theorem existsUnique_originalMarkedFamilyIso (M : MarkedPresentation T) :
    ∃! phi : CoordinateRing R →ₐ[R] T,
      ∃! C : WeierstrassCurve.VariableChange T,
        (originalMarkedPullback R phi).variableChange C = M ∧
          ∃ e : projectiveScheme M.curve ≅
              projectiveScheme (originalMarkedPullback R phi).curve,
            e.hom ≫ structureMorphism (originalMarkedPullback R phi).curve =
                structureMorphism M.curve ∧
            M.firstSection ≫ e.hom = (originalMarkedPullback R phi).firstSection ∧
            M.secondSection ≫ e.hom = (originalMarkedPullback R phi).secondSection ∧
            IsPullback
              (e.hom ≫ projectiveCoefficientMap (universalCurve R) phi.toRingHom)
              (structureMorphism M.curve) (structureMorphism (universalCurve R))
              (Spec.map (CommRingCat.ofHom phi.toRingHom)) := by
  obtain ⟨phi, ⟨C, hC, hCUnique⟩, hphiUnique⟩ := existsUnique_originalMarkedPullback R M
  refine ⟨phi, ⟨C, ⟨hC, ?_⟩, ?_⟩, ?_⟩
  · let e := (originalMarkedPullback R phi).projectiveIsoOfChange M C hC
    have he := (originalMarkedPullback R phi).projectiveIsoOfChange_over M C hC
    refine ⟨e, he,
      (originalMarkedPullback R phi).firstSection_projectiveIsoOfChange M C hC,
      (originalMarkedPullback R phi).secondSection_projectiveIsoOfChange M C hC, ?_⟩
    apply (projectiveCoefficient_isPullback (universalCurve R) phi.toRingHom).of_iso'
      e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simp only [Iso.refl_hom, Category.comp_id]
    · simpa only [Iso.refl_hom, Category.comp_id] using! he
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · intro D hD
    exact hCUnique D hD.1
  · intro psi hpsi
    apply hphiUnique psi
    obtain ⟨D, hD, _⟩ := hpsi
    refine ⟨D, hD.1, ?_⟩
    intro E hE
    exact (originalMarkedPullback R psi).variableChange_injective (hE.trans hD.1.symm)

end VasiuICM.StandardModularIntegralLevelThree

#check VasiuICM.StandardModularIntegralLevelThree.existsUnique_originalMarkedFamilyIso
