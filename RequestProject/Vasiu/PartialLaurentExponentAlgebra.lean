import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Common

/-! Actual partial Laurent exponents and the injective structural polynomial
map. This file does not yet assert that the resulting ring is a localization. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N))

def partialLaurentExponent : AddSubmonoid (Fin N → ℤ) where
  carrier := {e | ∀ i, i ∉ J → 0 ≤ e i}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    exact add_nonneg (ha i hi) (hb i hi)

def partialLaurentNatExponent : (Fin N →₀ ℕ) →+ partialLaurentExponent N J where
  toFun d := ⟨fun i => (d i : ℤ),by intro i hi; exact Int.natCast_nonneg _⟩
  map_zero' := by apply Subtype.ext; funext i; simp
  map_add' a b := by apply Subtype.ext; funext i; simp

theorem partialLaurentNatExponent_injective :
    Function.Injective (partialLaurentNatExponent N J) := by
  intro a b h
  apply Finsupp.ext
  intro i
  have hi := congrArg (fun e : partialLaurentExponent N J => e.val i) h
  exact Int.ofNat_inj.mp hi

def partialLaurentDenominatorExponent : partialLaurentExponent N J :=
  ⟨fun i => if i ∈ J then 1 else 0,by intro i hi; simp [hi]⟩

theorem partialLaurentExponent_clear (e : partialLaurentExponent N J) :
    ∃ n : ℕ, ∀ i, 0 ≤ e.val i + n * (partialLaurentDenominatorExponent N J).val i := by
  classical
  let n := Finset.univ.sup (fun i : Fin N => (-(e.val i)).toNat)
  refine ⟨n,?_⟩
  intro i
  by_cases hi : i ∈ J
  · have hle : (-(e.val i)).toNat ≤ n := Finset.le_sup (f := fun i : Fin N => (-(e.val i)).toNat) (Finset.mem_univ i)
    simp only [partialLaurentDenominatorExponent,hi,if_true,mul_one]
    omega
  · simpa [partialLaurentDenominatorExponent,hi] using! e.property i hi

variable (R : Type u) [CommRing R]
abbrev PartialLaurentRing := AddMonoidAlgebra R (partialLaurentExponent N J)

def partialLaurentPolynomialMap : MvPolynomial (Fin N) R →ₐ[R] PartialLaurentRing N J R :=
  AddMonoidAlgebra.mapDomainAlgHom R R (partialLaurentNatExponent N J)

theorem partialLaurentPolynomialMap_injective :
    Function.Injective (partialLaurentPolynomialMap N J R) :=
  AddMonoidAlgebra.mapDomain_injective (partialLaurentNatExponent_injective N J)

def partialLaurentBasis : Module.Basis (partialLaurentExponent N J) R (PartialLaurentRing N J R) :=
  AddMonoidAlgebra.basis _ _

@[simp] theorem partialLaurentPolynomialMap_C (r : R) :
    partialLaurentPolynomialMap N J R (MvPolynomial.C r) = algebraMap R (PartialLaurentRing N J R) r :=
  (partialLaurentPolynomialMap N J R).commutes r

end VasiuICM
#print axioms VasiuICM.partialLaurentExponent_clear
#print axioms VasiuICM.partialLaurentPolynomialMap_injective
