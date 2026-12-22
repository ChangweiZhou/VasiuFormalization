import RequestProject.Vasiu.StandardModularLevelThreeMarkedGroupSquare
import RequestProject.Vasiu.StandardModularLevelThreeUniversalMarkedFamily
import RequestProject.Vasiu.WeierstrassCubicProjectiveBaseChange

/-! # The original marked classifier yields an actual group-family comparison

The unique original classifying algebra map is realized by an actual
projective isomorphism preserving the two ordered sections, the origin,
the actual addition square and every multiplication-by-n map. The original
universal-family square is cartesian. Local presentation and descent for
arbitrary elliptic families remain separate geometric obligations.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]

/-- Every globally coordinate-marked equation has an actual marked projective
comparison with the original universal family, retaining its unique classifier. -/
theorem existsUnique_originalMarkedGroupFamilyIso (M : MarkedPresentation T) :
    ∃! phi : CoordinateRing R →ₐ[R] T,
      ∃! C : WeierstrassCurve.VariableChange T,
        (originalMarkedPullback R phi).variableChange C = M ∧
          ∃ e : projectiveScheme M.curve ≅
              projectiveScheme (originalMarkedPullback R phi).curve,
            e.hom ≫ structureMorphism (originalMarkedPullback R phi).curve =
                structureMorphism M.curve ∧
            M.firstSection ≫ e.hom = (originalMarkedPullback R phi).firstSection ∧
            M.secondSection ≫ e.hom = (originalMarkedPullback R phi).secondSection ∧
            yOriginSection M.curve ≫ e.hom =
              yOriginSection (originalMarkedPullback R phi).curve ∧
            (∀ n : ℕ, (projectiveCommGroupScheme M.curve).mulByN n ≫ e.hom =
              e.hom ≫ (projectiveCommGroupScheme (originalMarkedPullback R phi).curve).mulByN n) ∧
            (∃ e₂ : ProjectiveSquare M.curve ⟶
                ProjectiveSquare (originalMarkedPullback R phi).curve,
              e₂ ≫ pullback.fst (structureMorphism (originalMarkedPullback R phi).curve)
                (structureMorphism (originalMarkedPullback R phi).curve) =
                pullback.fst (structureMorphism M.curve) (structureMorphism M.curve) ≫ e.hom ∧
              e₂ ≫ pullback.snd (structureMorphism (originalMarkedPullback R phi).curve)
                (structureMorphism (originalMarkedPullback R phi).curve) =
                pullback.snd (structureMorphism M.curve) (structureMorphism M.curve) ≫ e.hom ∧
              projectiveAddition M.curve ≫ e.hom =
                e₂ ≫ projectiveAddition (originalMarkedPullback R phi).curve) ∧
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
      (originalMarkedPullback R phi).secondSection_projectiveIsoOfChange M C hC,
      (originalMarkedPullback R phi).origin_projectiveIsoOfChange M C hC,
      (fun n => (originalMarkedPullback R phi).mulByN_projectiveIsoOfChange M C hC n),
      ⟨(originalMarkedPullback R phi).projectiveSquareOfChange M C hC,
        (originalMarkedPullback R phi).projectiveSquareOfChange_fst M C hC,
        (originalMarkedPullback R phi).projectiveSquareOfChange_snd M C hC,
        (originalMarkedPullback R phi).addition_projectiveIsoOfChange M C hC⟩, ?_⟩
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

#check VasiuICM.StandardModularIntegralLevelThree.existsUnique_originalMarkedGroupFamilyIso
