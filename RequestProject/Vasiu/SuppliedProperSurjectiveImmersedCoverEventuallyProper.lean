import RequestProject.Vasiu.SuppliedImmersionEventuallyProper

/-! Conditional properness descent from a supplied proper surjective cover
which immerses into a supplied proper ambient scheme. Properness of the cover
is used only relative to the target; its structural properness at the original
base change is derived. This is not a construction of a Chow modification. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X Y P : Scheme.{u}}

theorem supplied_proper_surjective_immersed_cover_eventually_proper
    (p : X ⟶ Spec (.of D)) (r : Y ⟶ Spec (.of D))
    (q : P ⟶ Spec (.of D))
    (h : Y ⟶ X) (hh : h ≫ p = r)
    (j : Y ⟶ P) (hj : j ≫ q = r)
    [IsSeparated p] [LocallyOfFiniteType p]
    [QuasiCompact r] [QuasiSeparated r] [LocallyOfFinitePresentation r]
    [IsProper h] [Surjective h] [IsImmersion j] [IsProper q]
    [IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D R))))]
    (E0 : Subalgebra D R) (hE0 : E0.FG) :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧
      IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E)))) := by
  letI : IsProper (affineCoefficientBaseChangeMap r p h hh R) :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (affineCoefficientBaseChangeMap_isPullback r p h hh R).flip inferInstance
  letI : IsProper (pullback.snd r
      (Spec.map (CommRingCat.ofHom (algebraMap D R)))) := by
    have hc : IsProper (affineCoefficientBaseChangeMap r p h hh R ≫
        pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D R)))) :=
      inferInstance
    rw [affineCoefficientBaseChangeMap_structure] at hc
    exact hc
  obtain ⟨E,hE0E,hE,hproper⟩ :=
    supplied_immersion_eventually_proper r q j hj E0 hE0
  letI := hproper
  letI : Surjective (affineCoefficientBaseChangeMap r p h hh E) :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (affineCoefficientBaseChangeMap_isPullback r p h hh E).flip inferInstance
  letI : UniversallyClosed (affineCoefficientBaseChangeMap r p h hh E ≫
      pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E)))) := by
    rw [affineCoefficientBaseChangeMap_structure]
    infer_instance
  letI : UniversallyClosed (pullback.snd p
      (Spec.map (CommRingCat.ofHom (algebraMap D E)))) :=
    UniversallyClosed.of_comp_surjective
      (affineCoefficientBaseChangeMap r p h hh E) _
  exact ⟨E,hE0E,hE,⟨⟩⟩

end VasiuICM
#print axioms VasiuICM.supplied_proper_surjective_immersed_cover_eventually_proper
