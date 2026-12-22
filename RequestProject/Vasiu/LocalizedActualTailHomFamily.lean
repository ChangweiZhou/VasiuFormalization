import RequestProject.Vasiu.OriginalActualTailFiniteMorphismDescent
import RequestProject.Vasiu.ActualLocalizedBaseChangeSquares

/-! Transport of the existing original-tail finite Hom descent along a
cartesian localized ground square. The target and all source schemes are
unchanged. Localized ground equations are recovered by its monomorphism. -/
set_option autoImplicit false
noncomputable section
universe v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable {O : Type} [CommRing O] {b : ThreeDivisibleUnitDrinfeldLevel O}
variable {C K : Scheme}
variable (u : C ⟶ Spec (.of (actualStageRing O b)))
variable (vK : K ⟶ Spec (.of (originalPrescribedDrinfeldLimitRing O)))
variable (beta : K ⟶ C)
variable (h : IsPullback beta vK u
  (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))))

/-- Literal local/full pullback comparison with both legs retained. -/
def localizedActualTailFullIso {X : Scheme} (p : X ⟶ C) :
    pullback p beta ≅ pullback (p ≫ u)
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) :=
  localizedObjectBaseChangeIso vK beta
    (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) u h.flip p

@[reassoc (attr := simp)]
theorem localizedActualTailFullIso_hom_fst {X : Scheme} (p : X ⟶ C) :
    (localizedActualTailFullIso u vK beta h p).hom ≫ pullback.fst _ _ =
      pullback.fst p beta :=
  localizedObjectBaseChangeIso_fst vK beta
    (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) u h.flip p

@[reassoc (attr := simp)]
theorem localizedActualTailFullIso_hom_snd {X : Scheme} (p : X ⟶ C) :
    (localizedActualTailFullIso u vK beta h p).hom ≫ pullback.snd _ _ =
      pullback.snd p beta ≫ vK :=
  localizedObjectBaseChangeIso_snd vK beta
    (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) u h.flip p

@[reassoc (attr := simp)]
theorem localizedActualTailFullIso_inv_fst {X : Scheme} (p : X ⟶ C) :
    (localizedActualTailFullIso u vK beta h p).inv ≫ pullback.fst p beta =
      pullback.fst (p ≫ u)
        (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) := by
  rw [← localizedActualTailFullIso_hom_fst u vK beta h p,
    Iso.inv_hom_id_assoc]

/-- One original tail object carries the complete finite localized map family.
No group laws or localized-refinement comparison are assumed here. -/
theorem exists_localized_actualTail_morphism_family
    [Mono u] [QuasiCompact u] [QuasiSeparated u] [LocallyOfFinitePresentation u]
    {ι : Type v} [Fintype ι] (X : ι → Scheme) (p : ∀ z, X z ⟶ C)
    [∀ z, QuasiCompact (p z)] [∀ z, QuasiSeparated (p z)]
    {Y : Scheme} (q : Y ⟶ C) [LocallyOfFinitePresentation q]
    (a : ∀ z, pullback (p z) beta ⟶ Y)
    (ha : ∀ z, a z ≫ q = pullback.fst _ _ ≫ p z) :
    ∃ j : (Under b)ᵒᵖ,
      ∃ aE : ∀ z, actualTailBaseChangeObj (p z ≫ u) j ⟶ Y,
        (∀ z, (localizedActualTailFullIso u vK beta h (p z)).hom ≫
          actualTailBaseChangeProjection (p z ≫ u) j ≫ aE z = a z) ∧
        (∀ z, aE z ≫ q = pullback.fst _ _ ≫ p z) := by
  let aFull := fun z => (localizedActualTailFullIso u vK beta h (p z)).inv ≫ a z
  have hFull (z : ι) : aFull z ≫ (q ≫ u) =
      pullback.fst (p z ≫ u)
        (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) ≫
          (p z ≫ u) := by
    dsimp only [aFull]
    calc
      _ = (localizedActualTailFullIso u vK beta h (p z)).inv ≫ (a z ≫ q) ≫ u := by
        simp only [Category.assoc]
      _ = (localizedActualTailFullIso u vK beta h (p z)).inv ≫
          (pullback.fst (p z) beta ≫ p z) ≫ u := by rw [ha z]
      _ = _ := by simp only [Category.assoc, localizedActualTailFullIso_inv_fst_assoc]
  obtain ⟨j,aE,hread,hover⟩ :=
    exists_actualTail_stage_morphism_family X (fun z => p z ≫ u) (q ≫ u) aFull hFull
  refine ⟨j,aE,?_,?_⟩
  · intro z
    rw [hread z]
    dsimp only [aFull]
    rw [Iso.hom_inv_id_assoc]
  · intro z
    apply (cancel_mono u).mp
    simpa only [Category.assoc] using! hover z

end VasiuICM
#print axioms VasiuICM.localizedActualTailFullIso
#print axioms VasiuICM.exists_localized_actualTail_morphism_family
