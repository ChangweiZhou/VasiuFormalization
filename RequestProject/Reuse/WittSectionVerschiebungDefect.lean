import RequestProject.Reuse.OddPrimeWittDefectRestricted
import RequestProject.Reuse.WittSectionRestrictedSubring
import Mathlib.RingTheory.WittVector.Identities

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A k : Type*) [CommRing A] [CommRing k]
  [CharP k p] [PerfectRing k p]

theorem wittSection_verschiebung_defect (s : WittVector p k →+* WittVector p A)
    (hs : ∀ a, WittVector.frobenius (s a) = s (WittVector.frobenius a))
    (a : WittVector p k) : ∃ b : WittVector p k,
      WittVector.verschiebung (s a) - s (WittVector.verschiebung a) =
        (WittVector.verschiebung (1 : WittVector p A) - (p : WittVector p A)) * s b := by
  obtain ⟨b,hb⟩ := (WittVector.frobenius_bijective p k).surjective a
  refine ⟨b, ?_⟩
  subst a
  rw [WittVector.verschiebung_frobenius, map_mul, map_natCast, ← hs]
  have hv := WittVector.verschiebung_mul_frobenius (1 : WittVector p A) (s b)
  rw [one_mul] at hv
  rw [hv]
  ring

theorem wittSectionRestrictedSubring_verschiebung_mem (hp : 3 ≤ p)
    (ρ : A →+* k) (s : WittVector p k →+* WittVector p A)
    (hs : ∀ a, WittVector.frobenius (s a) = s (WittVector.frobenius a))
    (w : WittVector p A) (hw : w ∈ wittSectionRestrictedSubring p A k ρ s) :
    WittVector.verschiebung w ∈ wittSectionRestrictedSubring p A k ρ s := by
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb⟩ := wittSection_verschiebung_defect p A k s hs a
  refine ⟨WittVector.verschiebung a, ?_⟩
  have hJ : (p : A) ∈ RingHom.ker ρ := by simp
  have hd := wittIdealRestricted_mul p A (RingHom.ker ρ) _ (s b)
    (oddPrime_witt_defect_restricted p hp A (RingHom.ker ρ) hJ)
  have he : WittVector.verschiebung w - s (WittVector.verschiebung a) =
      WittVector.verschiebung (w-s a) +
        (WittVector.verschiebung (s a) - s (WittVector.verschiebung a)) := by
    rw [map_sub]
    abel
  rw [he, hb]
  exact wittIdealRestricted_add p A (RingHom.ker ρ) _ _
    (wittIdealRestricted_verschiebung p A (RingHom.ker ρ) _ ha) hd

end VasiuICM
