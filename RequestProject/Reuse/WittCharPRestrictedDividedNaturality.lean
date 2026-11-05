import RequestProject.Reuse.WittCharPRestrictedDividedFrobenius

/-! Native zero-head ideal maps and divided-Frobenius compatibility for characteristic-p test rings. -/
noncomputable section
universe uA uB uK uL
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (B : Type uB) [CommRing B] [CharP B p]
variable (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
variable (ρA : A →+* k) (hA : Function.Surjective ρA)
variable (ρB : B →+* l) (hB : Function.Surjective ρB)
variable (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
variable (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)
local notation "WA" => wittCharPRestrictedSubring p A k ρA hA N hN
local notation "WB" => wittCharPRestrictedSubring p B l ρB hB M hM
local notation "IA" => RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)
local notation "IB" => RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)
local notation "g" => wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft

theorem wittCharPRestrictedMap_constantCoeff (w : WA) :
    wittCharPRestrictedConstantCoeff p B l ρB hB M hM (g w) =
      f (wittCharPRestrictedConstantCoeff p A k ρA hA N hN w) := by
  change (WittVector.map f (w : WittVector p A)).coeff 0 = f ((w : WittVector p A).coeff 0)
  exact WittVector.map_coeff f (w : WittVector p A) 0

/-- This map uses the inherited ideal scalar actions and the actual restricted ring homomorphism. -/
def wittCharPRestrictedIdealMap : IA →ₛₗ[g] IB where
  toFun z := ⟨g (z : WA), by
    change wittCharPRestrictedConstantCoeff p B l ρB hB M hM (g (z : WA)) = 0
    rw [wittCharPRestrictedMap_constantCoeff]
    have hz : wittCharPRestrictedConstantCoeff p A k ρA hA N hN (z : WA) = 0 := z.property
    rw [hz, map_zero]⟩
  map_add' z w := by apply Subtype.ext; exact map_add g (z : WA) (w : WA)
  map_smul' a z := by
    apply Subtype.ext
    change g (a * (z : WA)) = g a * g (z : WA)
    exact map_mul g a z

theorem wittCharPRestrictedIdealMap_coe (z : IA) :
    (wittCharPRestrictedIdealMap p A k B l ρA hA ρB hB N M hN hM f t hft z : WB) =
      g (z : WA) := rfl

/-- Divided Frobenius commutes with the actual test-algebra map, with multiplier exactly one. -/
theorem wittCharPRestrictedMap_divided (z : IA) :
    g (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN z) =
      wittCharPRestrictedDividedFrobenius p B l ρB hB M hM
        (wittCharPRestrictedIdealMap p A k B l ρA hA ρB hB N M hN hM f t hft z) := by
  apply Subtype.ext
  apply WittVector.ext
  intro i
  rfl

theorem wittCharPRestrictedIdealMap_VElement (w : WA) :
    wittCharPRestrictedIdealMap p A k B l ρA hA ρB hB N M hN hM f t hft
        (wittCharPRestrictedVElement p A k ρA hA N hN w) =
      wittCharPRestrictedVElement p B l ρB hB M hM (g w) := by
  apply Subtype.ext
  exact (wittCharPRestrictedMap_operators p A k B l ρA hA ρB hB N M hN hM f t hft w).2
end VasiuICM
