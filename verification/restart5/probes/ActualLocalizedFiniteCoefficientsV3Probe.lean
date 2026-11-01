import RequestProject.Vasiu.ActualBaseChangeFiniteCoefficients
import RequestProject.Vasiu.ActualLocalizedTailComparison

/-! Finitely many coefficients of the actual full localization descend to
one actual localized original stage, with the original localized maps. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i)

theorem actualLocalizedStage_cocone_apply (j : Under i)
    (a : (originalStageBaseChangeDiagram R i (.of (Localization.Away s))
      (CommRingCat.ofHom (algebraMap (actualStageRing R i) (Localization.Away s)))).obj j) :
    actualLocalizedStageToFull R i s j ((actualLocalizedStageIso R i s j).hom a) =
      (actualLocalizedFullIso R i s).hom
        ((originalStageBaseChangeCocone R i (.of (Localization.Away s))
          (CommRingCat.ofHom (algebraMap (actualStageRing R i) (Localization.Away s)))).ι.app j a) := by
  let ej := actualLocalizedStageIso R i s j
  let e := actualLocalizedFullIso R i s
  let c := originalStageBaseChangeCocone R i (.of (Localization.Away s))
    (CommRingCat.ofHom (algebraMap (actualStageRing R i) (Localization.Away s)))
  have hm := congrArg (fun h => ej.hom ≫ h) (actualLocalizedStage_cocone R i s j)
  change ej.hom ≫ (ej.inv ≫ c.ι.app j ≫ e.hom) =
    ej.hom ≫ CommRingCat.ofHom (actualLocalizedStageToFull R i s j) at hm
  simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp] at hm
  exact (congrArg (fun h => h a) hm).symm

private theorem commRingIso_hom_inv_apply {A B : CommRingCat} (e : A ≅ B) (x : B) :
    e.hom (e.inv x) = x := Iso.inv_hom_id_apply e x

theorem actualLocalized_exists_stage_finset
    (t : Finset (actualLocalizedFullRing R i s)) :
    ∃ j : Under i, ∀ x ∈ t, x ∈ Set.range (actualLocalizedStageToFull R i s j) := by
  classical
  let C := CommRingCat.of (Localization.Away s)
  let f := CommRingCat.ofHom (algebraMap (actualStageRing R i) (Localization.Away s))
  let c := originalStageBaseChangeCocone R i C f
  let e := actualLocalizedFullIso R i s
  obtain ⟨j,hj⟩ := originalBaseChange_exists_stage_finset R i C f (t.image e.inv)
  refine ⟨j,?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := hj (e.inv x) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  let ej := actualLocalizedStageIso R i s j
  refine ⟨ej.hom a,?_⟩
  rw [actualLocalizedStage_cocone_apply,ha]
  exact commRingIso_hom_inv_apply e x

theorem actualLocalized_exists_stage_polynomial_lifts
    (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) (actualLocalizedFullRing R i s)) :
    ∃ j : Under i, ∃ p0 : Fin m → MvPolynomial (Fin n) (actualLocalizedStageRing R i s j),
      ∀ k, MvPolynomial.map (actualLocalizedStageToFull R i s j) (p0 k) = p k := by
  classical
  let t := Finset.univ.biUnion (fun k => (p k).coeffs)
  obtain ⟨j,hj⟩ := actualLocalized_exists_stage_finset R i s t
  have h (k : Fin m) : p k ∈ Set.range (MvPolynomial.map (actualLocalizedStageToFull R i s j)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact hj a (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,ha⟩)
  choose p0 hp0 using h
  exact ⟨j,p0,hp0⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalized_exists_stage_polynomial_lifts
