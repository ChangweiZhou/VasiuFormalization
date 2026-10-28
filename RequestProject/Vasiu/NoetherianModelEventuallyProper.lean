import RequestProject.Vasiu.FiniteCoverEventuallyProper
import RequestProject.Vasiu.NoetherianIrreducibleClosedCover
import RequestProject.Vasiu.IrreducibleSchemeEventuallyProper

/-! Actual eventual properness over a noetherian coefficient ring. The finite
closed component family and every component's Chow modification are produced
from the given scheme; no compactification or Chow-cover hypothesis remains. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  [IsNoetherianRing D] {X : Scheme.{u}}

theorem noetherian_model_eventually_proper
    (p : X ⟶ Spec (.of D)) [QuasiCompact p] [IsSeparated p]
    [LocallyOfFiniteType p]
    [IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D R))))]
    (E0 : Subalgebra D R) (hE0 : E0.FG) :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧
      IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E)))) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := ⟨⟩
  refine finite_cover_eventually_proper
    (irreducibleClosedComponentScheme X) (irreducibleClosedComponentι X) p ?_ E0 hE0 ?_
  · intro x
    have hx : x ∈ ⋃ Z : IrreducibleClosedComponentIndex X,
        Set.range (irreducibleClosedComponentι X Z) := by
      rw [irreducibleClosedComponents_cover]
      trivial
    exact Set.mem_iUnion.mp hx
  · intro Z
    let c := irreducibleClosedComponentι X Z
    let pZ := c ≫ p
    letI : IsProper (affineCoefficientBaseChangeMap pZ p c rfl R) :=
      MorphismProperty.of_isPullback (P := @IsProper)
        (affineCoefficientBaseChangeMap_isPullback pZ p c rfl R).flip inferInstance
    letI : IsProper (pullback.snd pZ
        (Spec.map (CommRingCat.ofHom (algebraMap D R)))) := by
      have hc : IsProper (affineCoefficientBaseChangeMap pZ p c rfl R ≫
          pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D R)))) :=
        inferInstance
      rw [affineCoefficientBaseChangeMap_structure] at hc
      exact hc
    obtain ⟨E,_,hE,hproper⟩ := irreducible_scheme_eventually_proper pZ E0 hE0
    exact ⟨E,hE,hproper⟩

end VasiuICM
#print axioms VasiuICM.noetherian_model_eventually_proper
