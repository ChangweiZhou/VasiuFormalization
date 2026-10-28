import RequestProject.Vasiu.AffineCoefficientBaseChangeNaturality
import RequestProject.Vasiu.PointedIteratedPullbackComparison
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Iterated coefficient extension preserves the SAME actual morphism,
without affineness assumptions on its source or target. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D : Type u} [CommRing D] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  (f : X ⟶ Y) (hf : f ≫ q = p)

@[reassoc]
theorem affineCoefficientBaseChangeMap_structure (E : Type u) [CommRing E] [Algebra D E] :
    affineCoefficientBaseChangeMap p q f hf E ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [affineCoefficientBaseChangeMap,pullback.map]

variable (E T : Type u) [CommRing E] [CommRing T]
  [Algebra D E] [Algebra D T] [Algebra E T] [IsScalarTower D E T]

theorem coefficientSpecMap_comp :
    Spec.map (CommRingCat.ofHom (algebraMap E T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap D E)) =
        Spec.map (CommRingCat.ofHom (algebraMap D T)) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (IsScalarTower.algebraMap_apply D E T r).symm

def affineCoefficientIteratedIso :
    pullback (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E))))
      (Spec.map (CommRingCat.ofHom (algebraMap E T))) ≅
    pullback p (Spec.map (CommRingCat.ofHom (algebraMap D T))) :=
  iteratedPullbackComparison p (Spec.map (CommRingCat.ofHom (algebraMap D E)))
    (Spec.map (CommRingCat.ofHom (algebraMap E T)))
    (Spec.map (CommRingCat.ofHom (algebraMap D T))) (coefficientSpecMap_comp E T)

theorem affineCoefficientBaseChangeMap_iterated :
    (affineCoefficientIteratedIso p E T).hom ≫ affineCoefficientBaseChangeMap p q f hf T =
      affineCoefficientBaseChangeMap
        (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E))))
        (pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap D E))))
        (affineCoefficientBaseChangeMap p q f hf E)
        (affineCoefficientBaseChangeMap_structure p q f hf E) T ≫
      (affineCoefficientIteratedIso q E T).hom := by
  apply pullback.hom_ext
  · simp [affineCoefficientIteratedIso,affineCoefficientBaseChangeMap,pullback.map,
      Category.assoc,iteratedPullbackComparison_hom_fst,iteratedPullbackComparison_hom_fst_assoc]
  · simp [affineCoefficientIteratedIso,affineCoefficientBaseChangeMap,pullback.map,
      Category.assoc,iteratedPullbackComparison_hom_snd,iteratedPullbackComparison_hom_snd_assoc]

theorem affineCoefficientBaseChangeMap_iterated_closedImmersion_iff :
    IsClosedImmersion (affineCoefficientBaseChangeMap
        (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E))))
        (pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap D E))))
        (affineCoefficientBaseChangeMap p q f hf E)
        (affineCoefficientBaseChangeMap_structure p q f hf E) T) ↔
      IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf T) := by
  let g := affineCoefficientBaseChangeMap
    (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E))))
    (pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap D E))))
    (affineCoefficientBaseChangeMap p q f hf E)
    (affineCoefficientBaseChangeMap_structure p q f hf E) T
  constructor
  · intro h
    letI := h
    have hc : IsClosedImmersion ((affineCoefficientIteratedIso p E T).hom ≫
        affineCoefficientBaseChangeMap p q f hf T) := by
      rw [affineCoefficientBaseChangeMap_iterated]
      infer_instance
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
      (affineCoefficientIteratedIso p E T).hom _).mp hc
  · intro h
    letI := h
    have hc : IsClosedImmersion (g ≫ (affineCoefficientIteratedIso q E T).hom) := by
      change IsClosedImmersion (_ ≫ (affineCoefficientIteratedIso q E T).hom)
      rw [← affineCoefficientBaseChangeMap_iterated]
      infer_instance
    exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)
      g (affineCoefficientIteratedIso q E T).hom).mp hc

end VasiuICM
#print axioms VasiuICM.affineCoefficientBaseChangeMap_structure
#print axioms VasiuICM.affineCoefficientIteratedIso
#print axioms VasiuICM.affineCoefficientBaseChangeMap_iterated
#print axioms VasiuICM.affineCoefficientBaseChangeMap_iterated_closedImmersion_iff
