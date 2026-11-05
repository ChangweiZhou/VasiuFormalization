import RequestProject.Reuse.WittCharPRestrictedJacobson
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.LocalRing.Basic

/-! Locality of nilpotent residue thickenings and their canonical characteristic-p restricted Witt rings. -/
noncomputable section
universe uA uK
namespace VasiuICM

/-- Nilpotent residue kernels detect units through the actual quotient equivalence. -/
theorem wittTest_isUnit_iff_residue
    (A : Type uA) [CommRing A] (k : Type uK) [Field k]
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (a : A) :
    IsUnit a ↔ ρ a ≠ 0 := by
  constructor
  · intro ha
    exact (ha.map ρ).ne_zero
  · intro ha
    let e := ρ.quotientKerEquivOfSurjective hρ
    have hu : IsUnit (Ideal.Quotient.mk (RingHom.ker ρ) a) := by
      have he : e.symm (ρ a) = Ideal.Quotient.mk (RingHom.ker ρ) a := by
        exact e.symm_apply_apply (Ideal.Quotient.mk (RingHom.ker ρ) a)
      rw [← he]
      exact (isUnit_iff_ne_zero.mpr ha).map e.symm.toRingHom
    have hnil : IsNilpotent (RingHom.ker ρ) := ⟨N, hN⟩
    exact hnil.isUnit_quotient_mk_iff.mp hu

theorem wittTest_isLocalRing
    (A : Type uA) [CommRing A] (k : Type uK) [Field k]
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) : IsLocalRing A := by
  letI : Nontrivial A := ρ.domain_nontrivial
  apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
  intro a b hab
  by_cases ha : ρ a = 0
  · right
    apply (wittTest_isUnit_iff_residue A k ρ hρ N hN b).mpr
    have he := congrArg ρ hab
    rw [map_add, map_one, ha, zero_add] at he
    rw [he]
    exact one_ne_zero
  · exact Or.inl ((wittTest_isUnit_iff_residue A k ρ hρ N hN a).mpr ha)

variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN

def wittCharPRestrictedResidue : B →+* k :=
  ρ.comp (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)

theorem wittCharPRestricted_isUnit_iff_residue (w : B) :
    IsUnit w ↔ wittCharPRestrictedResidue p A k ρ hρ N hN w ≠ 0 :=
  (wittCharPRestricted_isUnit_iff_head p A k ρ hρ N hN w).trans
    (wittTest_isUnit_iff_residue A k ρ hρ N hN
      (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN w))

theorem wittCharPRestricted_isLocalRing : IsLocalRing B := by
  let r := wittCharPRestrictedResidue p A k ρ hρ N hN
  letI : Nontrivial B := r.domain_nontrivial
  apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
  intro a b hab
  by_cases ha : r a = 0
  · right
    apply (wittCharPRestricted_isUnit_iff_residue p A k ρ hρ N hN b).mpr
    have he := congrArg r hab
    rw [map_add, map_one, ha, zero_add] at he
    change r b ≠ 0
    rw [he]
    exact one_ne_zero
  · exact Or.inl ((wittCharPRestricted_isUnit_iff_residue p A k ρ hρ N hN a).mpr ha)
end VasiuICM
