import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace VasiuICM
variable (A k : Type*) [CommRing A] [CommRing k] (m : Ideal A)
    (ρ : A →+* k) (hm : RingHom.ker ρ = m)

def idealPowerResidueMap (n : ℕ) (hn : 1≤n) : (A ⧸ m^n) →+* k :=
  Ideal.Quotient.lift (m^n) ρ (fun x hx => hm.symm.le (Ideal.pow_le_self (Nat.ne_of_gt hn) hx))

theorem idealPowerResidueMap_mk (n : ℕ) (hn : 1≤n) (x : A) :
    idealPowerResidueMap A k m ρ hm n hn (Ideal.Quotient.mk (m^n) x) = ρ x := rfl

theorem idealPowerResidueMap_kernel (n : ℕ) (hn : 1≤n) :
    RingHom.ker (idealPowerResidueMap A k m ρ hm n hn) =
      Ideal.map (Ideal.Quotient.mk (m^n)) m := by
  rw [idealPowerResidueMap,Ideal.ker_quotient_lift,hm]
end VasiuICM
