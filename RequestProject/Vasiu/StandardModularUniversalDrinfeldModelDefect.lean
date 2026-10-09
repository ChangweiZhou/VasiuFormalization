import RequestProject.Vasiu.StandardModularUniversalDrinfeldBoundedModels
import RequestProject.Reuse.AnthropicUniformSmoothnessDefect

/-! # A uniform smoothness defect for the original integral model family

The bound is constructed from the original proper generic elliptic curve.
It is uniform over the finite model family and all index-one DVR points.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [Algebra (CoordinateRing R) K]

theorem exists_universalDrinfeldGenericModelFamily_bounded_defect
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra O K] [IsFractionRing O K] :
    ∃ M : ModelFamily O K (universalDrinfeldGenericGroup R K).hom,
      Finite M.ι ∧
      (∀ i, IsAffine (M.X i) ∧ IsSeparated (M.str i) ∧ Flat (M.str i) ∧
        LocallyOfFiniteType (M.str i) ∧ QuasiCompact (M.str i)) ∧
      M.CatchesIndexOnePoints ∧
      ∃ C : ℕ, ∀ i, ∀ (O' : Type) [CommRing O'] [IsDomain O']
        [IsDiscreteValuationRing O'] [Algebra O O'],
        Ideal.map (algebraMap O O') (IsLocalRing.maximalIdeal O) =
          IsLocalRing.maximalIdeal O' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap O O'))) (M.str i),
          smoothnessDefect (M.str i) x.1 ≤ C := by
  classical
  obtain ⟨M, hfin, hmodel, hcatch⟩ := exists_universalDrinfeldGenericModelFamily R K O
  haveI : Finite M.ι := hfin
  letI := Fintype.ofFinite M.ι
  have hb : ∀ i, ∃ c : ℕ, ∀ (O' : Type) [CommRing O'] [IsDomain O']
      [IsDiscreteValuationRing O'] [Algebra O O'],
      Ideal.map (algebraMap O O') (IsLocalRing.maximalIdeal O) =
        IsLocalRing.maximalIdeal O' →
      ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap O O'))) (M.str i),
        smoothnessDefect (M.str i) x.1 ≤ c := by
    intro i
    haveI : LocallyOfFiniteType (M.str i) := (hmodel i).2.2.2.1
    haveI : QuasiCompact (M.str i) := (hmodel i).2.2.2.2
    have hsm : Smooth (pullback.snd (M.str i) (specGenericFibreInclusion O K)) := by
      rw [← (M.chart i).2]
      infer_instance
    exact exists_forall_smoothnessDefect_le_of_smooth_pullback_snd K (M.str i) hsm
  choose c hc using hb
  refine ⟨M, hfin, hmodel, hcatch, ∑ i, c i, ?_⟩
  intro i O' _ _ _ _ h x
  refine (hc i O' h x).trans ?_
  exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)

end VasiuICM.StandardModularUniversalProjectiveCurve

