import Mathlib

set_option backward.isDefEq.respectTransparency false

/-!
# Pinned API audit: projector and perfect-pairing algebra

This scratch file audits the exact APIs needed for the first algebraic paragraph
of Proposition `prop:lie-recovery` in `Vasiu_integral_models_streamlined.tex`.

Answers:

1. `Submodule.projectionOnto p q h : E →ₗ[R] p` is the pinned projection,
   with `linearProjOfIsCompl_apply_left/right` and
   `linearProjOfIsCompl_apply_eq_zero_iff` as usable formulas.
2. Mathlib gives `(p × q) ≃ₗ[R] E` as `prodEquivOfIsCompl`; the requested
   orientation is its inverse.
3. Extend a functional on `p` by `projection.dualMap` (precomposition).
4. Restrict an ambient functional by `p.subtype.dualMap`.
5. The dual projector is extension composed with restriction.  This uses only
   contravariance of `dualMap`, never finite dimensionality or reflexivity.
6. `LinearMap.ext` twice (first on functionals and then on their arguments),
   together with `LinearMap.dualMap_apply`, handles maps into `Module.Dual`.

The convenient projection API is present.  Two requested names are not present
under those exact names: the complement criterion is the lattice-level
`isCompl_iff`, not `Submodule.isCompl_iff`; and there is no
`LinearEquiv.ofSurjective` (surjectivity is instead used through range or paired
with injectivity for `LinearEquiv.ofBijective`).  `LinearEquiv.prod` is likewise
not the product constructor name in this pinned version.
-/

#check IsCompl
#check isCompl_iff
#check Submodule.comap
#check Submodule.map
#check Submodule.subtype
/- `Submodule.range` is not present; range is namespaced under `LinearMap`. -/
#check LinearMap.range
#check LinearMap.ker
#check LinearMap.IsProj
#check LinearMap.proj
#check Submodule.prodEquivOfIsCompl
#check Submodule.projectionOnto
#check Submodule.projectionOnto_apply_left
#check Submodule.projectionOnto_apply_right
#check Submodule.projectionOnto_apply_eq_zero_iff
#check Submodule.ker_projectionOnto
#check LinearMap.ker_eq_bot
#check LinearEquiv.ofBijective
#check LinearEquiv.ofInjective
#check Module.Dual
#check LinearMap.dualMap
#check LinearMap.dualMap_apply
#check LinearMap.restrictScalars
#check LinearMap.domRestrict
#check LinearMap.codRestrict
#check LinearMap.comp
#check LinearMap.rangeRestrict
#check Submodule.inclusion
#check LinearMap.ext

universe uR uE

section
variable {R : Type uR} {E : Type uE} [CommRing R]
  [AddCommGroup E] [Module R E]
variable (p q : Submodule R E) (h : IsCompl p q)

/-- Requested orientation of the canonical decomposition. -/
noncomputable example : E ≃ₗ[R] p × q :=
  (p.prodEquivOfIsCompl q h).symm

/-- Pinned summand-valued projection. -/
noncomputable example : E →ₗ[R] p := p.projectionOnto q h

/-- Restriction of ambient functionals. -/
example : Module.Dual R E →ₗ[R] Module.Dual R p := p.subtype.dualMap

/-- Extension of summand functionals by the projection. -/
noncomputable example : Module.Dual R p →ₗ[R] Module.Dual R E :=
  (p.projectionOnto q h).dualMap

/-- Dual projector without any finite-dimensional hypothesis. -/
noncomputable example : Module.Dual R E →ₗ[R] Module.Dual R E :=
  (p.projectionOnto q h).dualMap.comp p.subtype.dualMap

end
