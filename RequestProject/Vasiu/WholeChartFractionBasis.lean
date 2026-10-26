import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Module

/-! A basis of the WHOLE finite chart algebra localizes to a basis of its
original fraction field over the original base fraction field. The compatibility
data are actual scalar towers; no integral-closure or branch-localization input. -/
noncomputable section
universe u v w z
open scoped nonZeroDivisors
namespace VasiuICM.RationalExtension

variable (P : Type u) [CommRing P] [IsDomain P]
  (B : Type v) [CommRing B] [IsDomain B] [Algebra P B]
  [Module.Finite P B] [Module.IsTorsionFree P B]
  (E : Type w) [Field E] [Algebra P E] [IsFractionRing P E]
  (F : Type z) [Field F] [Algebra B F] [IsFractionRing B F]
  [Algebra P F] [IsScalarTower P B F]
  [Algebra E F] [IsScalarTower P E F]

def wholeChartFractionBasis {ι : Type*} (b : Module.Basis ι P B) : Module.Basis ι E F := by
  letI : Algebra.IsAlgebraic P B := inferInstance
  letI : IsLocalization (Algebra.algebraMapSubmonoid B P⁰) F := inferInstance
  exact b.localizationLocalization E P⁰ F

theorem wholeChartFractionBasis_apply {ι : Type*} (b : Module.Basis ι P B) (i : ι) :
    wholeChartFractionBasis P B E F b i = algebraMap B F (b i) := by
  exact b.localizationLocalization_apply E P⁰ F i

theorem wholeChartFractionBasis_repr {ι : Type*} (b : Module.Basis ι P B) (x : B) (i : ι) :
    (wholeChartFractionBasis P B E F b).repr (algebraMap B F x) i =
      algebraMap P E (b.repr x i) := by
  exact b.localizationLocalization_repr_algebraMap E P⁰ F x i

theorem finite_wholeChartFractionField {ι : Type*} [Finite ι] (b : Module.Basis ι P B) :
    Module.Finite E F :=
  Module.Finite.of_basis (wholeChartFractionBasis P B E F b)

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.wholeChartFractionBasis
#print axioms VasiuICM.RationalExtension.wholeChartFractionBasis_apply
#print axioms VasiuICM.RationalExtension.finite_wholeChartFractionField
