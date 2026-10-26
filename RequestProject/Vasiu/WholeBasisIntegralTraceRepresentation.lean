import RequestProject.Vasiu.WholeChartFractionBasis
import Mathlib.RingTheory.Trace.Basic

/-! Every original whole-lattice linear functional has a genuine ordinary
field-trace representative, using the SAME localized whole basis. This says
nothing yet about the integrality of that representative. -/
noncomputable section
universe u v w z t
open scoped BigOperators nonZeroDivisors
namespace VasiuICM
variable (P : Type u) [CommRing P] [IsDomain P]
  (B : Type v) [CommRing B] [IsDomain B] [Algebra P B]
  [Module.Finite P B] [Module.IsTorsionFree P B]
  (E : Type w) [Field E] [Algebra P E] [IsFractionRing P E]
  (F : Type z) [Field F] [Algebra B F] [IsFractionRing B F]
  [Algebra P F] [IsScalarTower P B F]
  [Algebra E F] [IsScalarTower P E F]
  [Module.Finite E F] [Algebra.IsSeparable E F]
  {ι : Type t} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι P B)

include P b in
 theorem wholeBasis_trace_separates (x y : F)
    (h : ∀ c : B, Algebra.trace E F (x * algebraMap B F c) =
      Algebra.trace E F (y * algebraMap B F c)) : x = y := by
  let bF := RationalExtension.wholeChartFractionBasis P B E F b
  apply bF.traceDual.repr.injective
  apply Finsupp.ext
  intro i
  rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_repr_apply]
  change Algebra.trace E F (x * bF i) = Algebra.trace E F (y * bF i)
  rw [show bF i = algebraMap B F (b i) from
    RationalExtension.wholeChartFractionBasis_apply P B E F b i]
  exact h (b i)

include P b in
 theorem exists_wholeBasis_traceRepresentative (ell : B →ₗ[P] P) :
    ∃ x : F, ∀ c : B,
      Algebra.trace E F (x * algebraMap B F c) = algebraMap P E (ell c) := by
  let bF := RationalExtension.wholeChartFractionBasis P B E F b
  let x : F := ∑ i, (algebraMap P E (ell (b i))) • bF.traceDual i
  let L : B →ₗ[P] E := ((Algebra.trace E F).restrictScalars P).comp
    ((LinearMap.mulLeft P x).comp ((Algebra.linearMap B F).restrictScalars P))
  let R : B →ₗ[P] E := (Algebra.linearMap P E).comp ell
  have hLR : L = R := by
    apply b.ext
    intro j
    change Algebra.trace E F (x * algebraMap B F (b j)) = algebraMap P E (ell (b j))
    rw [← RationalExtension.wholeChartFractionBasis_apply P B E F b j]
    change Algebra.trace E F (x * bF j) = _
    simp only [x, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
      Module.Basis.trace_traceDual_mul, smul_eq_mul]
    simp
  refine ⟨x,fun c => ?_⟩
  exact LinearMap.congr_fun hLR c

end VasiuICM
#print axioms VasiuICM.wholeBasis_trace_separates
#print axioms VasiuICM.exists_wholeBasis_traceRepresentative
