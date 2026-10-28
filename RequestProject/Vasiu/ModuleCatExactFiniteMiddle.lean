import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic

/-! Finiteness in an exact module segment, without assuming its right-hand
map surjective. The actual connecting image is a Noetherian submodule. -/
noncomputable section
universe u v
open CategoryTheory
namespace VasiuICM
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem moduleCat_exact_middle_finite
    (S : ShortComplex (ModuleCat.{v} R)) (hS : S.Exact)
    [Module.Finite R S.X₁] [Module.Finite R S.X₃] :
    Module.Finite R S.X₂ := by
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
  letI : Module.Finite R (LinearMap.range S.f.hom) := inferInstance
  letI : Module.Finite R (LinearMap.range S.g.hom) := inferInstance
  exact Module.Finite.of_exact hex.linearMap_rangeRestrict S.g.hom.surjective_rangeRestrict

end VasiuICM
#print axioms VasiuICM.moduleCat_exact_middle_finite
