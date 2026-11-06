import RequestProject.Reuse.NilpotentIdealAugmentationAlgebra
import RequestProject.Reuse.IdealPowerQuotientImageNilpotent
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Actual multivariable truncated polynomial nil tests.
The ideal is the native ideal of variables; each test is its actual image in
the ideal-power quotient. This is not coordinate bijectivity or representation.
No augmentation descent or formal group structure is asserted here. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilAlgebra
universe uA uσ
variable (A : Type uA) [CommRing A] (σ : Type uσ)

abbrev polynomial := MvPolynomial σ A
/-- The literal native ideal spanned by all variables. Source inspection finds
this same body for Mathlib's idealOfVars; no equality with that unimported
constant is asserted or checked in this module. -/
abbrev variableIdeal : Ideal (polynomial A σ) :=
  Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))
abbrev quotient (n : ℕ) := polynomial A σ ⧸ (variableIdeal A σ) ^ (n + 1)
abbrev imageIdeal (n : ℕ) : Ideal (quotient A σ n) :=
  Ideal.map (Ideal.Quotient.mk ((variableIdeal A σ) ^ (n + 1))) (variableIdeal A σ)

attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

theorem imageIdeal_pow_eq_bot (n : ℕ) : (imageIdeal A σ n) ^ (n + 1) = ⊥ :=
  idealPowerQuotient_image_pow_zero (polynomial A σ) (variableIdeal A σ) (n + 1)

/-- The existing category object, with exact positive nilpotence bound n+1. -/
abbrev object (n : ℕ) : AugmentationNilAlgebra.{uA, max uA uσ} A :=
  NilpotentIdealAugmentation.ofPositivePowEqBot A (quotient A σ n) (imageIdeal A σ n)
    (n + 1) (Nat.zero_lt_succ n) (imageIdeal_pow_eq_bot A σ n)

/-- Finite coordinates fit the common base/test universe, without any hypothesis on A. -/
abbrev finiteObject (r n : ℕ) : AugmentationNilAlgebra.{uA,uA} A := object A (Fin r) n

/-- An actual ideal representative in the quotient image. -/
def mkIdeal (n : ℕ) (p : variableIdeal A σ) : imageIdeal A σ n :=
  ⟨Ideal.Quotient.mk ((variableIdeal A σ) ^ (n + 1)) p,
    Ideal.mem_map_of_mem _ p.property⟩

/-- Every image-ideal element has an ideal representative, not merely an ambient one. -/
theorem mkIdeal_surjective (n : ℕ) : Function.Surjective (mkIdeal A σ n) := by
  intro x
  obtain ⟨p, hp, hpx⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp x.property
  exact ⟨⟨p, hp⟩, Subtype.ext hpx⟩

/-- The actual adjacent quotient map, as an A-algebra homomorphism. -/
def ambientStep (n : ℕ) : quotient A σ (n + 1) →ₐ[A] quotient A σ n :=
  Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

theorem ambientStep_toRingHom (n : ℕ) :
    (ambientStep A σ n).toRingHom =
      idealPowerQuotientStep (polynomial A σ) (variableIdeal A σ) (n + 1) := rfl

/-- Restriction is justified on representatives in the variable ideal. -/
theorem ambientStep_mem_imageIdeal (n : ℕ) (x : imageIdeal A σ (n + 1)) :
    ambientStep A σ n (x : quotient A σ (n + 1)) ∈ imageIdeal A σ n := by
  obtain ⟨p, rfl⟩ := mkIdeal_surjective A σ (n + 1) x
  change Ideal.Quotient.mk ((variableIdeal A σ) ^ (n + 1)) (p : polynomial A σ) ∈ _
  exact Ideal.mem_map_of_mem _ p.property

/-- Actual nonunital algebra map on the native image ideals, hence category objects. -/
def step (n : ℕ) : object A σ (n + 1) →ₙₐ[A] object A σ n where
  toFun x := ⟨ambientStep A σ n x, ambientStep_mem_imageIdeal A σ n x⟩
  map_zero' := Subtype.ext (map_zero (ambientStep A σ n))
  map_add' x y := Subtype.ext (map_add (ambientStep A σ n) (x : quotient A σ (n + 1)) (y : quotient A σ (n + 1)))
  map_mul' x y := Subtype.ext (map_mul (ambientStep A σ n) (x : quotient A σ (n + 1)) (y : quotient A σ (n + 1)))
  map_smul' a x := Subtype.ext (map_smul (ambientStep A σ n) a (x : quotient A σ (n + 1)))

@[simp] theorem step_mkIdeal (n : ℕ) (p : variableIdeal A σ) :
    step A σ n (mkIdeal A σ (n + 1) p) = mkIdeal A σ n p := rfl

/-- Explicit representative lifting proves restriction-surjectivity. -/
theorem step_surjective (n : ℕ) : Function.Surjective (step A σ n) := by
  intro x
  obtain ⟨p, rfl⟩ := mkIdeal_surjective A σ n x
  exact ⟨mkIdeal A σ (n + 1) p, step_mkIdeal A σ n p⟩

/-- The actual restricted kernel is square-zero, using the existing ambient kernel theorem. -/
theorem step_kernel_mul_zero (n : ℕ) (x y : object A σ (n + 1))
    (hx : step A σ n x = 0) (hy : step A σ n y = 0) : x * y = 0 := by
  have hx' : (x : quotient A σ (n + 1)) ∈
      RingHom.ker (idealPowerQuotientStep (polynomial A σ) (variableIdeal A σ) (n + 1)) := by
    exact congrArg (fun z : object A σ n => (z : quotient A σ n)) hx
  have hy' : (y : quotient A σ (n + 1)) ∈
      RingHom.ker (idealPowerQuotientStep (polynomial A σ) (variableIdeal A σ) (n + 1)) := by
    exact congrArg (fun z : object A σ n => (z : quotient A σ n)) hy
  apply Subtype.ext
  exact idealPowerQuotientStep_kernel_mul_zero (polynomial A σ) (variableIdeal A σ)
    (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) ⟨x, hx'⟩ ⟨y, hy'⟩

end VasiuICM.TruncatedPolynomialNilAlgebra

set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.TruncatedPolynomialNilAlgebra.polynomial
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.polynomial
#check @VasiuICM.TruncatedPolynomialNilAlgebra.variableIdeal
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.variableIdeal
#check @VasiuICM.TruncatedPolynomialNilAlgebra.quotient
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.quotient
#check @VasiuICM.TruncatedPolynomialNilAlgebra.imageIdeal
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.imageIdeal
#check @VasiuICM.TruncatedPolynomialNilAlgebra.imageIdeal_pow_eq_bot
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.imageIdeal_pow_eq_bot
#check @VasiuICM.TruncatedPolynomialNilAlgebra.object
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.object
#check @VasiuICM.TruncatedPolynomialNilAlgebra.finiteObject
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.finiteObject
#check @VasiuICM.TruncatedPolynomialNilAlgebra.mkIdeal
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.mkIdeal
#check @VasiuICM.TruncatedPolynomialNilAlgebra.mkIdeal_surjective
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.mkIdeal_surjective
#check @VasiuICM.TruncatedPolynomialNilAlgebra.ambientStep
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.ambientStep
#check @VasiuICM.TruncatedPolynomialNilAlgebra.ambientStep_toRingHom
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.ambientStep_toRingHom
#check @VasiuICM.TruncatedPolynomialNilAlgebra.ambientStep_mem_imageIdeal
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.ambientStep_mem_imageIdeal
#check @VasiuICM.TruncatedPolynomialNilAlgebra.step
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.step
#check @VasiuICM.TruncatedPolynomialNilAlgebra.step_mkIdeal
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.step_mkIdeal
#check @VasiuICM.TruncatedPolynomialNilAlgebra.step_surjective
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.step_surjective
#check @VasiuICM.TruncatedPolynomialNilAlgebra.step_kernel_mul_zero
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.step_kernel_mul_zero
