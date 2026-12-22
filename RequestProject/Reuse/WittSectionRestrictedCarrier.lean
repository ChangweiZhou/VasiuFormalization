import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A k : Type*) [CommRing A] [CommRing k]

def wittIdealRestricted (J : Ideal A) (w : WittVector p A) : Prop :=
  (∀ n, w.coeff n ∈ J) ∧ ∀ N : ℕ, ∃ M : ℕ, ∀ n ≥ M, w.coeff n ∈ J^N

def wittSectionRestrictedCarrier (ρ : A →+* k) (s : WittVector p k →+* WittVector p A) :
    Set (WittVector p A) :=
  {w | ∃ b : WittVector p k, wittIdealRestricted p A (RingHom.ker ρ) (w - s b)}

theorem wittSectionRestricted_witness (ρ : A →+* k)
    (s : WittVector p k →+* WittVector p A)
    (hs : (WittVector.map ρ).comp s = RingHom.id (WittVector p k))
    (w : WittVector p A) (b : WittVector p k)
    (hb : wittIdealRestricted p A (RingHom.ker ρ) (w-s b)) :
    WittVector.map ρ w = b := by
  have hz : WittVector.map ρ (w-s b) = 0 := by
    apply WittVector.ext
    intro n
    simpa only [WittVector.map_coeff, WittVector.zero_coeff] using! hb.1 n
  rw [map_sub, sub_eq_zero] at hz
  exact hz.trans (RingHom.congr_fun hs b)

theorem wittSectionRestricted_witness_unique (ρ : A →+* k)
    (s : WittVector p k →+* WittVector p A)
    (hs : (WittVector.map ρ).comp s = RingHom.id (WittVector p k))
    (w : WittVector p A) (a b : WittVector p k)
    (ha : wittIdealRestricted p A (RingHom.ker ρ) (w-s a))
    (hb : wittIdealRestricted p A (RingHom.ker ρ) (w-s b)) : a=b :=
  (wittSectionRestricted_witness p A k ρ s hs w a ha).symm.trans
    (wittSectionRestricted_witness p A k ρ s hs w b hb)

end VasiuICM
