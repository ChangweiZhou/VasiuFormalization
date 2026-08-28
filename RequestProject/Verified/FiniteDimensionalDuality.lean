import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual bijectivity for vector spaces

This file exposes the duality used to pass from the tangent isomorphism in
Lemma `lem:tangent` of `Vasiu_integral_models_streamlined.tex` back to the
cotangent map.  The pinned Mathlib theorem is stronger than the requested
finite-dimensional statement: over a field it requires no finite-dimensional
hypotheses.
-/

universe uK uM uN

namespace LinearMap

/-- **Dual-to-primal bijectivity used in Lemma `lem:tangent`.**

Although stated with the finite-dimensional hypotheses available in the
manuscript, this follows directly from Mathlib's stronger theorem. -/
theorem bijective_of_dual_bijective
    {k : Type uK} {M : Type uM} {N : Type uN} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [FiniteDimensional k M] [FiniteDimensional k N]
    (f : M →ₗ[k] N) (hdual : Function.Bijective f.dualMap) :
    Function.Bijective f :=
  dualMap_bijective_iff.mp hdual

/-- **Primal-to-dual bijectivity used in Lemma `lem:tangent`.** -/
theorem dual_bijective_of_bijective
    {k : Type uK} {M : Type uM} {N : Type uN} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [FiniteDimensional k M] [FiniteDimensional k N]
    (f : M →ₗ[k] N) (hf : Function.Bijective f) :
    Function.Bijective f.dualMap :=
  dualMap_bijective_iff.mpr hf

end LinearMap

namespace DualityUniverseRegression

/-- Unequal-universe regression for the dual-to-primal implication used in
Lemma `lem:tangent`. -/
example
    {k : Type uK} {M : Type uM} {N : Type uN} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [FiniteDimensional k M] [FiniteDimensional k N]
    (f : M →ₗ[k] N) (h : Function.Bijective f.dualMap) :
    Function.Bijective f :=
  LinearMap.bijective_of_dual_bijective f h

/-- Unequal-universe regression for the primal-to-dual implication used in
Lemma `lem:tangent`. -/
example
    {k : Type uK} {M : Type uM} {N : Type uN} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [FiniteDimensional k M] [FiniteDimensional k N]
    (f : M →ₗ[k] N) (h : Function.Bijective f) :
    Function.Bijective f.dualMap :=
  LinearMap.dual_bijective_of_bijective f h

end DualityUniverseRegression
