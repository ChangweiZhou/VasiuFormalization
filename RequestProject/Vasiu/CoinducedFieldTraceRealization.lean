import RequestProject.Vasiu.WholeBasisIntegralTraceRepresentation
import RequestProject.Vasiu.CoinducedHomModule
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.Tactic.Ring

/-! Actual B-linear realization of the coinduced whole-lattice dual in the
original fraction field by ordinary trace. No different equality is used. -/
noncomputable section
universe u v w z t
open scoped nonZeroDivisors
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

 def coinducedTraceElement (ell : CoHom P B P) : F :=
  Classical.choose (exists_wholeBasis_traceRepresentative P B E F b (CoHom.toLin ell))

 theorem coinducedTraceElement_spec (ell : CoHom P B P) (c : B) :
    Algebra.trace E F (coinducedTraceElement P B E F b ell * algebraMap B F c) =
      algebraMap P E (ell c) :=
  Classical.choose_spec (exists_wholeBasis_traceRepresentative P B E F b (CoHom.toLin ell)) c

 theorem coinducedTraceElement_injective :
    Function.Injective (coinducedTraceElement P B E F b) := by
  intro ell psi h
  apply CoHom.ext
  intro c
  apply IsFractionRing.injective P E
  rw [← coinducedTraceElement_spec P B E F b ell c,
    ← coinducedTraceElement_spec P B E F b psi c,h]

 theorem coinducedTraceElement_add (ell psi : CoHom P B P) :
    coinducedTraceElement P B E F b (ell+psi) =
      coinducedTraceElement P B E F b ell + coinducedTraceElement P B E F b psi := by
  apply wholeBasis_trace_separates P B E F b
  intro c
  simp only [add_mul, map_add, coinducedTraceElement_spec, CoHom.add_apply]

 theorem coinducedTraceElement_smul (a : B) (ell : CoHom P B P) :
    coinducedTraceElement P B E F b (a • ell) =
      a • coinducedTraceElement P B E F b ell := by
  apply wholeBasis_trace_separates P B E F b
  intro c
  rw [coinducedTraceElement_spec, CoHom.smul_apply]
  have hm : (a • coinducedTraceElement P B E F b ell) * algebraMap B F c =
      coinducedTraceElement P B E F b ell * algebraMap B F (a*c) := by
    simp only [Algebra.smul_def,map_mul]
    ring
  rw [hm,coinducedTraceElement_spec]

 def coinducedTraceRealization : CoHom P B P →ₗ[B] F where
  toFun := coinducedTraceElement P B E F b
  map_add' := coinducedTraceElement_add P B E F b
  map_smul' := coinducedTraceElement_smul P B E F b

 theorem coinducedTraceRealization_trace :
    coinducedTraceRealization P B E F b (CoHom.of (Algebra.trace P B)) = 1 := by
  letI : Module.Free P B := Module.Free.of_basis b
  letI : Algebra.IsAlgebraic P B := inferInstance
  letI : IsLocalization (Algebra.algebraMapSubmonoid B P⁰) F := inferInstance
  apply wholeBasis_trace_separates P B E F b
  intro c
  rw [one_mul]
  exact (coinducedTraceElement_spec P B E F b _ c).trans
    (Algebra.trace_localization P P⁰ (Rₘ:=E) (Sₘ:=F) c).symm

 theorem coinducedTraceRealization_integral (ell : CoHom P B P) :
    ∀ c : B, Algebra.trace E F
      (coinducedTraceRealization P B E F b ell * algebraMap B F c) ∈ (algebraMap P E).range := by
  intro c
  exact ⟨ell c,(coinducedTraceElement_spec P B E F b ell c).symm⟩

 theorem exists_coinducedTraceRealization_of_integral (x : F)
    (hx : ∀ c : B, Algebra.trace E F (x * algebraMap B F c) ∈ (algebraMap P E).range) :
    ∃ ell : CoHom P B P, coinducedTraceRealization P B E F b ell = x := by
  let L : B →ₗ[P] E := ((Algebra.trace E F).restrictScalars P).comp
    ((LinearMap.mulLeft P x).comp ((Algebra.linearMap B F).restrictScalars P))
  let e := LinearEquiv.ofInjective (Algebra.linearMap P E) (IsFractionRing.injective P E)
  let ell : CoHom P B P := CoHom.of
    (e.symm.toLinearMap.comp (L.codRestrict (Algebra.linearMap P E).range (fun c => hx c)))
  have he : ∀ c : B, algebraMap P E (ell c) = Algebra.trace E F (x * algebraMap B F c) := by
    intro c
    exact congrArg Subtype.val (e.apply_symm_apply ⟨L c,hx c⟩)
  refine ⟨ell,?_⟩
  apply wholeBasis_trace_separates P B E F b
  intro c
  exact (coinducedTraceElement_spec P B E F b ell c).trans (he c)

end VasiuICM
#print axioms VasiuICM.coinducedTraceRealization
#print axioms VasiuICM.coinducedTraceRealization_trace
