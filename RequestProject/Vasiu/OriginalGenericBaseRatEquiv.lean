import RequestProject.Vasiu.StandardModularArithmeticGenericCarrier
import RequestProject.Reuse.AtPrimeFractionRingAlgebra

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
namespace VasiuICM.StandardModularLevelThreeGenericScheme
open ModularCurveLiteralSemantics StandardModularVa3ComparisonBase

/-- Abstract fraction-field lift. A typed AlgHom fixes coercion inference. -/
def rationalFractionLiftAlgEquiv (R : Type) [CommRing R] [IsDomain R]
    [CharZero R] [Algebra R ℚ] [FaithfulSMul R ℚ] : FractionRing R ≃ₐ[R] ℚ := by
  let f : FractionRing R →ₐ[R] ℚ :=
    { toRingHom := IsFractionRing.lift (FaithfulSMul.algebraMap_injective R ℚ)
      commutes' := fun x => IsFractionRing.lift_algebraMap
        (FaithfulSMul.algebraMap_injective R ℚ) x }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · exact f.toRingHom.injective
  · intro q
    refine ⟨(q : FractionRing R), ?_⟩
    exact map_ratCast f.toRingHom q

variable (p : ℕ) (hp : p.Prime)
local instance originalLocalRatAlgebra : Algebra (basePrime p hp).localRing ℚ :=
  (localRingToRat p hp).toAlgebra
local instance originalLocalRatFaithful : FaithfulSMul (basePrime p hp).localRing ℚ :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (localRingToRat_injective p hp)
local instance originalLocalCharZero : CharZero (basePrime p hp).localRing := by
  refine ⟨fun m n h => ?_⟩
  have hq : (m : ℚ) = (n : ℚ) := by
    simpa only [map_natCast] using! congrArg (localRingToRat p hp) h
  exact Nat.cast_injective hq

-- Mathlib Dec 2026: `≃ₐ` now asks for bare `Add`/`Mul`/`SMul`, and would take the Ore
-- localization's own ones; keep the ring structure and the algebra found by instance search,
-- as in the v4.34 statement (`instAlgebraAtPrimeFractionRing`).
local instance : Add (FractionRing (basePrime p hp).localRing) := Distrib.toAdd
local instance : Mul (FractionRing (basePrime p hp).localRing) := Distrib.toMul
local instance (priority := high) :
    SMul (basePrime p hp).localRing (FractionRing (basePrime p hp).localRing) := Algebra.toSMul

/-- The actual specified generic-base map, bundled as an algebra equivalence. -/
def originalGenericBaseRatEquiv :
    FractionRing (basePrime p hp).localRing ≃ₐ[(basePrime p hp).localRing] ℚ :=
by
  -- This is the existing AtPrime/Ore algebra diamond, resolved by equality;
  -- the result's algebra remains the original arithmetic AtPrime algebra.
  convert rationalFractionLiftAlgEquiv (basePrime p hp).localRing using 1
  -- Mathlib v4.31: the remaining goals compare the two (equal) algebra structures.
  all_goals first
    | rfl
    | exact VasiuICM.AtPrimeFractionRingAlgebra.algebra_eq _
    | exact (VasiuICM.AtPrimeFractionRingAlgebra.algebra_eq _).symm
    | exact heq_of_eq (VasiuICM.AtPrimeFractionRingAlgebra.algebra_eq _)
    | with_unfolding_all rfl
    | exact congrArg (fun A : Algebra _ _ => A.toSMul)
        (VasiuICM.AtPrimeFractionRingAlgebra.algebra_eq _)

@[simp] theorem originalGenericBaseRatEquiv_apply
    (x : FractionRing (basePrime p hp).localRing) :
    originalGenericBaseRatEquiv p hp x = genericBaseToRat p hp x := by
  -- Do not require cast transport of the bundled AlgEquiv to be definitional.
  -- Every element of K is the rational cast of its image under the fixed map.
  have hx : ((genericBaseToRat p hp x : ℚ) : FractionRing (basePrime p hp).localRing) = x := by
    apply (genericBaseToRat p hp).injective
    exact map_ratCast (genericBaseToRat p hp) (genericBaseToRat p hp x)
  rw [← hx]
  simp only [map_ratCast, Rat.cast_id]

end VasiuICM.StandardModularLevelThreeGenericScheme
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.originalGenericBaseRatEquiv
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.originalGenericBaseRatEquiv_apply
