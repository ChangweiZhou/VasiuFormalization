import RequestProject.Vasiu.AffineCoefficientIteratedBaseChange
import RequestProject.Vasiu.FiniteCoefficientStageUpperBound
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Properness of the same structural morphism persists under coefficient
extension, with the literal iterated pullback comparison. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]

theorem coefficient_proper_stage_mono {X : Scheme.{u}} (p : X ⟶ Spec (.of D))
    {E F : Subalgebra D R} (hEF : E ≤ F)
    (h : IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E))))) :
    IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D F)))) := by
  letI : Algebra E F := (Subalgebra.inclusion hEF).toAlgebra
  letI : IsScalarTower D E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := h
  have hc : IsProper ((affineCoefficientIteratedIso p E F).hom ≫
      pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D F)))) := by
    rw [show (affineCoefficientIteratedIso p E F).hom ≫
        pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D F))) =
        pullback.snd (pullback.snd p
          (Spec.map (CommRingCat.ofHom (algebraMap D E))))
          (Spec.map (CommRingCat.ofHom (algebraMap E F))) from
      iteratedPullbackComparison_hom_snd _ _ _ _ _]
    infer_instance
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper)
    (affineCoefficientIteratedIso p E F).hom _).mp hc

theorem finite_coefficient_proper_common_stage {ι : Type v} [Fintype ι]
    (X : ι → Scheme.{u}) (p : ∀ i, X i ⟶ Spec (.of D))
    (E0 : Subalgebra D R) (hE0 : E0.FG)
    (h : ∀ i, ∃ E : Subalgebra D R, E.FG ∧
      IsProper (pullback.snd (p i) (Spec.map (CommRingCat.ofHom (algebraMap D E))))) :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧ ∀ i,
      IsProper (pullback.snd (p i) (Spec.map (CommRingCat.ofHom (algebraMap D E)))) := by
  classical
  choose E hE hp using h
  obtain ⟨F,hE0F,hF,hEF⟩ := finite_coefficient_stages_common_upper_bound E0 hE0 E hE
  exact ⟨F,hE0F,hF,fun i => coefficient_proper_stage_mono (p i) (hEF i) (hp i)⟩

end VasiuICM
#print axioms VasiuICM.coefficient_proper_stage_mono
#print axioms VasiuICM.finite_coefficient_proper_common_stage
