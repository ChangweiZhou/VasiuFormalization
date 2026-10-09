/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from the smooth-family construction in
P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing.lean
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob 6a2b446e682b9396cda01796aab7f43926d4e7ea.
Modified 2026-10-09: reuse the literal generic-fibre map and its proved identities
from the selected smoothening producer; retain every mathematical hypothesis.
See Anthropic/{LICENSE,NOTICE,NOS_SMOOTH_MODEL_FAMILY_SOURCES.json}.
-/
import RequestProject.Reuse.AnthropicNeronSmoothening

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)}

theorem NeronModelInfra.exists_smooth_modelFamily [Smooth gK]
    (M₀ : ModelFamily R K gK) (hfin : Finite M₀.ι)
    (hM₀ : ∀ i, IsSeparated (M₀.str i) ∧ LocallyOfFiniteType (M₀.str i) ∧ QuasiCompact (M₀.str i))
    (hpts : M₀.CatchesIndexOnePoints) :
    ∃ M : ModelFamily R K gK, Finite M.ι ∧
      (∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧ QuasiCompact (M.str i)) ∧
      M.CatchesIndexOnePoints := by
  classical

  have hK : ∀ i, Smooth (pullback.snd (M₀.str i) (specGenericFibreInclusion R K)) := fun i => by
    rw [← (M₀.chart i).2]
    infer_instance
  have H : ∀ i, ∃ (X' : Scheme.{u}) (u : X' ⟶ M₀.X i),
      Smooth (u ≫ M₀.str i) ∧ QuasiCompact (u ≫ M₀.str i) ∧ IsSeparated u ∧
      IsIso (NeronSmoothening.gfm K (M₀.str i) u) ∧
      ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (M₀.str i),
          ∃ x' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (u ≫ M₀.str i),
            x'.1 ≫ u = x.1 := fun i => by
    haveI := (hM₀ i).2.1; haveI := (hM₀ i).2.2
    exact NeronModelInfra.exists_smooth_hom_isIso_genericFibre_lift_of_isIndexOneExtension K (M₀.str i) (hK i)
  choose X' u hsm hqc hsep hiso hlift using H
  let M : ModelFamily R K gK :=
    { ι := M₀.ι
      X := X'
      str := fun i => u i ≫ M₀.str i
      chart := fun i => NeronModelInfra.modelPointComp ⟨NeronSmoothening.gfm K (M₀.str i) (u i), NeronSmoothening.gfm_snd K (M₀.str i) (u i)⟩ (M₀.chart i)
      isOpenImmersion_chart := fun i => by
        haveI := hiso i
        show IsOpenImmersion (NeronSmoothening.gfm K (M₀.str i) (u i) ≫ (M₀.chart i).1)
        infer_instance }
  refine ⟨M, hfin, fun i => ?_, ?_⟩
  · haveI := hsm i; haveI := hqc i; haveI := hsep i; haveI := (hM₀ i).1
    refine ⟨hsm i, ?_, ?_, hqc i⟩
    · show IsSeparated (u i ≫ M₀.str i); infer_instance
    · show LocallyOfFiniteType (u i ≫ M₀.str i); infer_instance
  · intro R' _ _ _ _ _ K' _ _ _ _ _ _ _ hidx a
    obtain ⟨i, x, hx⟩ := hpts R' K' hidx a
    obtain ⟨x', hx'⟩ := hlift i R' hidx x
    refine ⟨i, x', ?_⟩
    rw [← hx]
    apply Subtype.ext
    show (pointGenericFibre (K := K) (K' := K') x').1 ≫ NeronSmoothening.gfm K (M₀.str i) (u i) ≫ (M₀.chart i).1 =
      (pointGenericFibre (K := K) (K' := K') x).1 ≫ (M₀.chart i).1
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, NeronSmoothening.gfm_fst, ← Category.assoc, pointGenericFibre_coe_comp_fst, Category.assoc, hx',
        pointGenericFibre_coe_comp_fst]
    · rw [Category.assoc, NeronSmoothening.gfm_snd, pointGenericFibre_coe_comp_snd, pointGenericFibre_coe_comp_snd]


