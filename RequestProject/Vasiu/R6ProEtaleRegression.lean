import RequestProject.Conditional.GSTProEtaleAndDnHApplication

/-!
# R6 actual pro-étale regression

This fixture checks the source-facing Vasiu pro-étale carrier: an actual
étale-surjective map produces a one-stage cover, every realization is
surjective and factors through each actual finite level, and the definition
rejects the empty-to-`Spec ℤ` morphism.
-/

namespace VasiuICM

namespace ProEtale

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem actual_etale_surjective_map_is_vasiu_proetale
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : Etale f)
    (hsurj : Surjective f) :
    IsVasiuProEtaleCover f :=
  isVasiuProEtaleCover_of_etale_surjective f hf hsurj

theorem actual_proetale_cover_is_surjective
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : IsVasiuProEtaleCover f) :
    Surjective f :=
  h.surjective

theorem actual_proetale_realization_factors_through_each_level
    {Y : Scheme.{u}} {T : FiniteEtaleTower Y}
    (R : ProEtaleRealization T) (i : T.Level) :
    ∃ p : R.carrier ⟶ T.obj i,
      p ≫ T.toBase i = R.structureMorphism :=
  ⟨R.proj i, R.proj_toBase i⟩

/-- The actual cover carrier supplies the inverse-limit clause consumed by
the GST §8.2.3 assembly. -/
theorem actual_proetale_cover_exposes_gst_inverse_limit
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    (D : VasiuProEtaleCoverData f) :
    Conditional.GSTNormalizationIsInverseLimit D :=
  Conditional.GSTNormalizationIsInverseLimit.of_coverData D

theorem actual_vasiu_proetale_is_stable_under_base_change
    {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {p : X' ⟶ X} {g : Y' ⟶ Y}
    (sq : IsPullback p f' f g)
    (h : IsVasiuProEtaleCover f) :
    IsVasiuProEtaleCover f' :=
  IsVasiuProEtaleCover.of_isPullback sq h

theorem actual_vasiu_proetale_is_stable_under_etale_postcomposition
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} (h : IsVasiuProEtaleCover f)
    (g : Y ⟶ Z) (hg : Etale g) (hsurj : Surjective g) :
    IsVasiuProEtaleCover (f ≫ g) :=
  IsVasiuProEtaleCover.postcompose h g hg hsurj

theorem actual_proetale_realization_projects_to_a_level
    {Y : Scheme.{u}} {T : FiniteEtaleTower Y}
    (R : ProEtaleRealization T) (i₀ : T.Level)
    (hsurj : Surjective (R.proj i₀)) (hflat : Flat (R.proj i₀)) :
    IsVasiuProEtaleCover (R.proj i₀) :=
  isVasiuProEtaleCover_proj R i₀ hsurj hflat

theorem empty_morphism_is_not_actual_vasiu_proetale :
    ¬ IsVasiuProEtaleCover
      (Scheme.emptyTo (Spec (CommRingCat.of ℤ))) :=
  not_isVasiuProEtaleCover_emptyTo

end ProEtale

end VasiuICM
