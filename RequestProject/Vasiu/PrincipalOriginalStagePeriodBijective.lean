import RequestProject.Vasiu.PrincipalOriginalStagePeriodInjective
import RequestProject.Vasiu.PrincipalOriginalStagePeriodLift
import RequestProject.Vasiu.StandardModularMarkedPeriodSurjectivity

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Complex points of the finite stages at every level

For every level `N` divisible by `3` and prime to `p`, the period map from the complex Shimura
points `GL₂(ℚ) \ (ℍ^± × GL₂(𝔸_f)) / K(N)` to the complex points of the actual finite stage of the
modular tower is a bijection. The statement has no hypotheses beyond the level.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

/-- Any two maps from `Spec ℂ` to `Spec ℚ` agree. -/
theorem spec_complex_to_rat_ext (f g : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℚ)) :
    f = g := by
  obtain ⟨f', rfl⟩ := Spec.map_surjective f
  obtain ⟨g', rfl⟩ := Spec.map_surjective g
  congr 1
  apply CommRingCat.hom_ext
  exact Subsingleton.elim _ _

theorem principalOriginalStagePeriodMap_surjective (i : AwayRationalDrinfeldIndex p) :
    Function.Surjective (principalOriginalStagePeriodMap p hp h3p i) := by
  intro l
  let F : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (CoordinateRing ℚ)) :=
    l ≫ (awayIndependentRationalStage p i).baseMap
  let phi : CoordinateRing ℚ →ₐ[ℚ] ℂ := specOverNativeAlgHom F (spec_complex_to_rat_ext _ _)
  obtain ⟨⟨J, g0⟩, hJ⟩ := residualPeriodClassifyingMap_surjective phi
  apply exists_complexShimuraPoint_of_stagePoint p hp h3p i J g0 l
  refine (specOverNativeAlgHom_spec F (spec_complex_to_rat_ext _ _)).symm.trans ?_
  exact congrArg (fun a : CoordinateRing ℚ →ₐ[ℚ] ℂ => Spec.map (CommRingCat.ofHom a.toRingHom))
    hJ.symm

/-- The complex points of the finite stage at level `N` are the complex Shimura points at `K(N)`. -/
def principalOriginalStagePeriodEquiv (i : AwayRationalDrinfeldIndex p) :
    ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel i.val) ≃
      (Spec (CommRingCat.of ℂ) ⟶
        Spec (CommRingCat.of (awayIndependentRationalStage p i).carrier)) :=
  Equiv.ofBijective (principalOriginalStagePeriodMap p hp h3p i)
    ⟨principalOriginalStagePeriodMap_injective p hp h3p i,
      principalOriginalStagePeriodMap_surjective p hp h3p i⟩

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.principalOriginalStagePeriodEquiv
