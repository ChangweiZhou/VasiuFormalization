import Mathlib.Algebra.Module.LinearMap.Defs

namespace VasiuICM
universe uR uS uM uN
/-- Backward-applicable semilinearity: all map/action data are inferred from the target. -/
theorem semilinear_map_smul_eq_of_eq
    {R : Type uR} {S : Type uS} [Semiring R] [Semiring S]
    {M : Type uM} {N : Type uN} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module S N] {σ : R →+* S}
    {g : M →ₛₗ[σ] N} {b : R} {x : M} {y : N} (h : g x = y) :
    g (b • x) = σ b • y :=
  (g.map_smulₛₗ b x).trans (congrArg (fun z => σ b • z) h)
end VasiuICM
