import RequestProject.Reuse.WittSectionVerschiebungDefect

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A k : Type*) [CommRing A] [CommRing k]
  [CharP k p] [PerfectRing k p]

theorem wittSectionRestrictedSubring_verschiebung_reflect (hp : 3 ≤ p)
    (ρ : A →+* k) (s : WittVector p k →+* WittVector p A)
    (hs : ∀ a, WittVector.frobenius (s a) = s (WittVector.frobenius a))
    (hsplit : (WittVector.map ρ).comp s = RingHom.id (WittVector p k))
    (w : WittVector p A)
    (hw : WittVector.verschiebung w ∈ wittSectionRestrictedSubring p A k ρ s) :
    w ∈ wittSectionRestrictedSubring p A k ρ s := by
  obtain ⟨a,ha⟩ := hw
  have hae := wittSectionRestricted_witness p A k ρ s hsplit _ a ha
  rw [WittVector.map_verschiebung] at hae
  subst a
  refine ⟨WittVector.map ρ w, ?_⟩
  obtain ⟨b,hb⟩ := wittSection_verschiebung_defect p A k s hs (WittVector.map ρ w)
  have hJ : (p : A) ∈ RingHom.ker ρ := by simp
  have hd := wittIdealRestricted_mul p A (RingHom.ker ρ) _ (s b)
    (oddPrime_witt_defect_restricted p hp A (RingHom.ker ρ) hJ)
  have hv : wittIdealRestricted p A (RingHom.ker ρ)
      (WittVector.verschiebung (w-s (WittVector.map ρ w))) := by
    have he : WittVector.verschiebung (w-s (WittVector.map ρ w)) =
        (WittVector.verschiebung w - s (WittVector.verschiebung (WittVector.map ρ w))) -
          (WittVector.verschiebung (s (WittVector.map ρ w)) -
            s (WittVector.verschiebung (WittVector.map ρ w))) := by
      rw [map_sub]
      abel
    rw [he, hb, sub_eq_add_neg]
    exact wittIdealRestricted_add p A (RingHom.ker ρ) _ _ ha
      (wittIdealRestricted_neg p A (RingHom.ker ρ) _ hd)
  have ht := wittIdealRestricted_shift p A (RingHom.ker ρ) _ hv
  have he : (WittVector.verschiebung (w-s (WittVector.map ρ w))).shift 1 =
      w-s (WittVector.map ρ w) := by
    apply WittVector.ext
    intro n
    simp only [WittVector.shift_coeff, Nat.add_comm 1 n, WittVector.verschiebung_coeff_succ]
  rwa [he] at ht

end VasiuICM
