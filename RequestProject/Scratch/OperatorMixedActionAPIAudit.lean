import Mathlib
import RequestProject.Verified.MixedTensorInfinitesimalAction

/-!
# Operator/mixed-action API audit

This executable audit supports the infinitesimal-action compatibility required in §3.2
of `Vasiu_integral_models_streamlined.tex`.

Findings:
1. The pinned API does not expose a ready-made linear adjoint representation with the
   required type; it is constructed in `EndomorphismAdjointAction`.
2. The pinned API has composition bilinear maps but no generic induced Hom action with
   the required convention; it is constructed in `HomInfinitesimalAction`.
3. `LinearMap.comp_apply`, together with `LinearMap.sub_apply`, proves the pointwise
   formula for `A.comp f - f.comp B`.
4. `dualMap` is contravariant: for `f : U →ₗ V`, `f.dualMap : V* →ₗ U*`, and evaluation
   is precomposition.
5. The required negative dual adjoint is not an existing named transported action in
   the pinned API; its evaluation formula follows from `LinearMap.dualMap_apply`.
6. `LinearMap.ext` followed by `funext` (or two applications of `LinearMap.ext`) handles
   maps into a dual.
-/

#check Module.End
#check LieHom.toLinearMap
#check Ring.lie_def
#check LinearMap.comp
#check LinearMap.comp_apply
#check LinearMap.llcomp
#check LinearMap.llcomp_apply
#check LinearMap.lcomp
#check LinearMap.lcomp_apply
#check LinearMap.applyₗ
#check LinearMap.dualMap
#check LinearMap.dualMap_apply
#check LinearMap.compr₂
#check LinearMap.compr₂_apply
#check LinearMap.compl₂
#check LinearMap.compl₂_apply
#check LinearMap.rTensorHom
#check LinearMap.lTensorHom
#check TensorProduct.map
#check TensorProduct.induction_on
#check LinearEquiv.dualMap

-- The following requested descriptive names are absent in the pinned API:
-- `Module.End.lie_apply`, `LinearEquiv.intertwiningOperator`, `LinearEquiv.conj`.
