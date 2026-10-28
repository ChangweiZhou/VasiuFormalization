import RequestProject.Vasiu.AffineCoefficientBaseChangeCartesian
import RequestProject.Vasiu.AffineCoefficientIteratedBaseChange
import RequestProject.Vasiu.FiniteCoefficientStageUpperBound

/-! The SAME actual coefficient map retains closed immersion under every
coefficient enlargement, by its actual Cartesian square. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X Y : Scheme.{u}} (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  (f : X ⟶ Y) (hf : f ≫ q = p)

theorem coefficient_closedImmersion_stage_mono
    {E F : Subalgebra D R} (hEF : E ≤ F)
    (h : IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf E)) :
    IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf F) := by
  letI : Algebra E F := (Subalgebra.inclusion hEF).toAlgebra
  letI : IsScalarTower D E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := h
  apply (affineCoefficientBaseChangeMap_iterated_closedImmersion_iff p q f hf E F).mp
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (affineCoefficientBaseChangeMap_isPullback
      (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E))))
      (pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap D E))))
      (affineCoefficientBaseChangeMap p q f hf E)
      (affineCoefficientBaseChangeMap_structure p q f hf E) F).flip inferInstance

theorem finite_coefficient_closedImmersions_common_stage
    {ι : Type v} [Fintype ι] (X Y : ι → Scheme.{u})
    (p : ∀ i, X i ⟶ Spec (.of D)) (q : ∀ i, Y i ⟶ Spec (.of D))
    (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, f i ≫ q i = p i)
    (E0 : Subalgebra D R) (hE0 : E0.FG)
    (h : ∀ i, ∃ E : Subalgebra D R, E.FG ∧
      IsClosedImmersion (affineCoefficientBaseChangeMap (p i) (q i) (f i) (hf i) E)) :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧ ∀ i,
      IsClosedImmersion (affineCoefficientBaseChangeMap (p i) (q i) (f i) (hf i) E) := by
  classical
  choose E hE hc using h
  obtain ⟨F,hE0F,hF,hEF⟩ := finite_coefficient_stages_common_upper_bound E0 hE0 E hE
  exact ⟨F,hE0F,hF,fun i => coefficient_closedImmersion_stage_mono
    (p i) (q i) (f i) (hf i) (hEF i) (hc i)⟩

end VasiuICM
#print axioms VasiuICM.coefficient_closedImmersion_stage_mono
#print axioms VasiuICM.finite_coefficient_closedImmersions_common_stage
