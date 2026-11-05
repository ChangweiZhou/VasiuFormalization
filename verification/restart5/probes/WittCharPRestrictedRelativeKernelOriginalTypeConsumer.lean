import RequestProject.Reuse.WittCharPRestrictedRelativeKernel
noncomputable section
namespace VasiuICM
universe uA uK uB uL uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥) (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

theorem consumer_wittCharPRestrictedMap_kernel_coeff_iff (w : (wittCharPRestrictedSubring p A k ρA hA N hN)) :
    w ∈ RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) ↔ ∀ i, (w : WittVector p A).coeff i ∈ RingHom.ker f := by
  exact wittCharPRestrictedMap_kernel_coeff_iff p A k B l ρA hA ρB hB N M hN hM f t hft w

theorem consumer_wittCharPRestrictedMap_kernel_finite_support (w : (wittCharPRestrictedSubring p A k ρA hA N hN)) (hw : w ∈ RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) :
    ∃ T : ℕ, ∀ i ≥ T, (w : WittVector p A).coeff i = 0 := by
  exact wittCharPRestrictedMap_kernel_finite_support p A k B l ρA hA ρB hB N M hN hM f t hft w hw

theorem consumer_wittCharPRestrictedMap_kernel_of_coeff_finite (w : WittVector p A)
    (hc : ∀ i, w.coeff i ∈ RingHom.ker f)
    (ht : ∃ T : ℕ, ∀ i ≥ T, w.coeff i = 0) :
    ∃ z : (wittCharPRestrictedSubring p A k ρA hA N hN), (z : WittVector p A) = w ∧ z ∈ RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) := by
  exact wittCharPRestrictedMap_kernel_of_coeff_finite p A k B l ρA hA ρB hB N M hN hM f t hft w hc ht

include hft in
theorem consumer_wittCharPTestMap_kernel_le_residue : RingHom.ker f ≤ RingHom.ker ρA := by
  exact wittCharPTestMap_kernel_le_residue A k B l ρA ρB f t hft

include hft in
theorem consumer_wittCharPRestrictedRelative_mem (w : WittVector p A)
    (hw : w ∈ wittRestrictedIdeal p A (RingHom.ker f)) : w ∈ (wittCharPRestrictedSubring p A k ρA hA N hN) := by
  exact wittCharPRestrictedRelative_mem p A k B l ρA hA ρB N hN f t hft w hw

def consumer_wittCharPRestrictedRelativeKernelEquiv :
    RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) ≃+ wittRestrictedIdeal p A (RingHom.ker f) := by
  exact wittCharPRestrictedRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft

theorem consumer_wittCharPRestrictedRelativeKernelEquiv_coe (z : RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) :
    (wittCharPRestrictedRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft z : WittVector p A) = ((z : (wittCharPRestrictedSubring p A k ρA hA N hN)) : WittVector p A) := by
  exact wittCharPRestrictedRelativeKernelEquiv_coe p A k B l ρA hA ρB hB N M hN hM f t hft z

theorem consumer_wittCharPRestrictedRelativeKernelEquiv_symm_coe (z : wittRestrictedIdeal p A (RingHom.ker f)) :
    (((wittCharPRestrictedRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft).symm z : (wittCharPRestrictedSubring p A k ρA hA N hN)) : WittVector p A) = z := by
  exact wittCharPRestrictedRelativeKernelEquiv_symm_coe p A k B l ρA hA ρB hB N M hN hM f t hft z

end VasiuICM
