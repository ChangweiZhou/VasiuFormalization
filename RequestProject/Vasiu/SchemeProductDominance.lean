import RequestProject.Vasiu.SchemeDominance

/-! # Scheme-theoretic dominance of relative product maps

The product map factors into two flat base changes. The hypotheses state
exactly which structure morphisms supply those flat base changes; no
flatness of a concrete curve is assumed by an instance in this file.
-/

noncomputable section
namespace VasiuICM
open AlgebraicGeometry CategoryTheory Limits
universe u

/-- Changing the first factor of a relative product is a flat base change
when the second factor is flat over the base. -/
theorem schemeTheoreticallyDominant_pullback_map_left
    {U X V S : Scheme.{u}} (fU : U ⟶ S) (fX : X ⟶ S) (fV : V ⟶ S)
    (i : U ⟶ X) (hi : fU ≫ 𝟙 S = i ≫ fX)
    [IsSchemeTheoreticallyDominant i] [QuasiCompact i] [Flat fV] :
    IsSchemeTheoreticallyDominant
      (pullback.map fU fV fX fV i (𝟙 V) (𝟙 S) hi (by simp)) := by
  let p := pullback.map fU fV fX fV i (𝟙 V) (𝟙 S) hi (by simp)
  have hi' : fU = i ≫ fX := by simpa using! hi
  have H : IsPullback p (pullback.fst fU fV) (pullback.fst fX fV) i := by
    refine IsPullback.of_right
      (t := (IsPullback.of_hasPullback fX fV).flip) ?_ ?_
    · simpa only [p, pullback.map, pullback.lift_snd, Category.comp_id, ← hi']
        using (IsPullback.of_hasPullback fU fV).flip
    · simp only [p, pullback.map, pullback.lift_fst]
  exact IsSchemeTheoreticallyDominant.of_isPullback H.flip

/-- Changing the second factor of a relative product is a flat base change
when the first factor is flat over the base. -/
theorem schemeTheoreticallyDominant_pullback_map_right
    {X V Y S : Scheme.{u}} (fX : X ⟶ S) (fV : V ⟶ S) (fY : Y ⟶ S)
    (j : V ⟶ Y) (hj : fV ≫ 𝟙 S = j ≫ fY)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] [Flat fX] :
    IsSchemeTheoreticallyDominant
      (pullback.map fX fV fX fY (𝟙 X) j (𝟙 S) (by simp) hj) := by
  let p := pullback.map fX fV fX fY (𝟙 X) j (𝟙 S) (by simp) hj
  have hj' : fV = j ≫ fY := by simpa using! hj
  have H : IsPullback p (pullback.snd fX fV) (pullback.snd fX fY) j := by
    refine IsPullback.of_right
      (t := IsPullback.of_hasPullback fX fY) ?_ ?_
    · simpa only [p, pullback.map, pullback.lift_fst, Category.comp_id, ← hj']
        using IsPullback.of_hasPullback fX fV
    · simp only [p, pullback.map, pullback.lift_snd]
  exact IsSchemeTheoreticallyDominant.of_isPullback H.flip

/-- The relative product of two schematically dominant quasi-compact maps
is schematically dominant when the indicated opposite factors are flat. -/
theorem schemeTheoreticallyDominant_pullback_map
    {U V X Y S : Scheme.{u}}
    (fU : U ⟶ S) (fV : V ⟶ S) (fX : X ⟶ S) (fY : Y ⟶ S)
    (i : U ⟶ X) (j : V ⟶ Y)
    (hi : fU ≫ 𝟙 S = i ≫ fX) (hj : fV ≫ 𝟙 S = j ≫ fY)
    [IsSchemeTheoreticallyDominant i] [QuasiCompact i]
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    [Flat fX] [Flat fV] :
    IsSchemeTheoreticallyDominant
      (pullback.map fU fV fX fY i j (𝟙 S) hi hj) := by
  let p := pullback.map fU fV fX fV i (𝟙 V) (𝟙 S) hi (by simp)
  let q := pullback.map fX fV fX fY (𝟙 X) j (𝟙 S) (by simp) hj
  letI : IsSchemeTheoreticallyDominant p :=
    schemeTheoreticallyDominant_pullback_map_left fU fX fV i hi
  letI : IsSchemeTheoreticallyDominant q :=
    schemeTheoreticallyDominant_pullback_map_right fX fV fY j hj
  have hpq : p ≫ q = pullback.map fU fV fX fY i j (𝟙 S) hi hj := by
    apply pullback.hom_ext <;>
      simp only [p, q, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.comp_id, Category.id_comp]
  rw [← hpq]
  infer_instance

/-- Intersecting two dense quasi-compact open subobjects preserves density. -/
theorem schemeTheoreticallyDominant_open_intersection
    {U V X : Scheme.{u}} (i : U ⟶ X) (j : V ⟶ X)
    [IsSchemeTheoreticallyDominant i] [QuasiCompact i]
    [IsSchemeTheoreticallyDominant j] [IsOpenImmersion j] :
    IsSchemeTheoreticallyDominant (pullback.snd i j ≫ j) := by
  infer_instance

end VasiuICM
