import RequestProject.Vasiu.QuasiCompactTargetMapEventuallyClosedImmersion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! CONDITIONAL compactification receiver. An actual open immersion into a
proper model is an explicit INPUT, not a construction supplied by this theorem.
The original proper base change forces that same immersion eventually closed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X P : Scheme.{u}}

theorem supplied_compactification_eventually_proper
    (p : X ⟶ Spec (.of D)) (q : P ⟶ Spec (.of D))
    (j : X ⟶ P) (hj : j ≫ q = p)
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [IsOpenImmersion j] [IsProper q]
    [IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D R))))]
    (E0 : Subalgebra D R) (hE0 : E0.FG) :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧
      IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E)))) := by
  letI : IsOpenImmersion (affineCoefficientBaseChangeMap p q j hj R) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (affineCoefficientBaseChangeMap_isPullback p q j hj R).flip inferInstance
  letI : IsProper (affineCoefficientBaseChangeMap p q j hj R ≫
      pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap D R)))) := by
    rw [affineCoefficientBaseChangeMap_structure]
    infer_instance
  letI : IsProper (affineCoefficientBaseChangeMap p q j hj R) :=
    IsProper.of_comp _ (pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap D R))))
  letI : IsClosedImmersion (affineCoefficientBaseChangeMap p q j hj R) :=
    (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨E,hE0E,hE,hclosed⟩ := quasiCompactTargetMap_eventually_closedImmersion
    p q j hj E0 hE0
  letI := hclosed
  have hpE : IsProper (affineCoefficientBaseChangeMap p q j hj E ≫
      pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap D E)))) := by
    infer_instance
  rw [affineCoefficientBaseChangeMap_structure] at hpE
  exact ⟨E,hE0E,hE,hpE⟩

end VasiuICM
#print axioms VasiuICM.supplied_compactification_eventually_proper
