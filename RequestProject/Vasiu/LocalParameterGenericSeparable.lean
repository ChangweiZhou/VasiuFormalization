import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Localization.FractionRing

/-! A local parameter criterion for generic separability.
The local map is only essentially of finite type; no individual source
stalk is assumed finite over a target stalk. Residue separability and
maximal-ideal equality are real inputs to be produced geometrically. -/
noncomputable section
universe u v w w'
open scoped nonZeroDivisors
open IsLocalRing
namespace VasiuICM

theorem fractionField_isSeparable_of_local_parameter
    (R : Type u) (B : Type v) (E : Type w) (F : Type w')
    [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [IsLocalRing R] [IsLocalRing B] [Algebra R B]
    [IsLocalHom (algebraMap R B)] [Algebra.EssFiniteType R B]
    [Field E] [Field F]
    [Algebra R E] [IsFractionRing R E]
    [Algebra B F] [IsFractionRing B F]
    [Algebra R F] [IsScalarTower R B F]
    [Algebra E F] [IsScalarTower R E F]
    [Algebra.IsSeparable (ResidueField R) (ResidueField B)]
    (hmax : (maximalIdeal R).map (algebraMap R B) = maximalIdeal B) :
    Algebra.IsSeparable E F := by
  letI : Algebra.FormallyUnramified R B :=
    Algebra.FormallyUnramified.of_map_maximalIdeal hmax
  letI : Algebra.FormallyUnramified B F :=
    Algebra.FormallyUnramified.of_isLocalization (Rₘ := F) B⁰
  letI : Algebra.FormallyUnramified R F :=
    Algebra.FormallyUnramified.comp R B F
  letI : Algebra.FormallyUnramified E F :=
    Algebra.FormallyUnramified.of_restrictScalars R E F
  letI : Algebra.EssFiniteType B F :=
    Algebra.EssFiniteType.of_isLocalization F B⁰
  letI : Algebra.EssFiniteType R F := Algebra.EssFiniteType.comp R B F
  letI : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp R E F
  exact Algebra.FormallyUnramified.isSeparable E F

end VasiuICM


#print axioms VasiuICM.fractionField_isSeparable_of_local_parameter
