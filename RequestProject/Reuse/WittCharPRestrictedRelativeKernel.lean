import RequestProject.Reuse.WittCharPRestrictedSubring
import RequestProject.Reuse.WittRelativeMapKernel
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

/-- The actual restricted-map kernel retains the literal coefficient kernel. -/
theorem wittCharPRestrictedMap_kernel_coeff_iff (w : (wittCharPRestrictedSubring p A k ρA hA N hN)) :
    w ∈ RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) ↔ ∀ i, (w : WittVector p A).coeff i ∈ RingHom.ker f := by
  constructor
  · intro hw
    have hzero : WittVector.map f (w : WittVector p A) = 0 := by
      exact congrArg (fun z : (wittCharPRestrictedSubring p B l ρB hB M hM) => (z : WittVector p B)) hw
    exact (WittVector.map_eq_zero_iff f).mp hzero
  · intro hc
    change (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) w = 0
    apply Subtype.ext
    exact (WittVector.map_eq_zero_iff f).mpr hc

/-- Kernel membership kills the residue section, so the actual Witt vector has finite support. -/
theorem wittCharPRestrictedMap_kernel_finite_support (w : (wittCharPRestrictedSubring p A k ρA hA N hN)) (hw : w ∈ RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) :
    ∃ T : ℕ, ∀ i ≥ T, (w : WittVector p A).coeff i = 0 := by
  have hc := (wittCharPRestrictedMap_kernel_coeff_iff p A k B l ρA hA ρB hB N M hN hM f t hft w).mp hw
  have hz : WittVector.map ρA (w : WittVector p A) = 0 := by
    apply WittVector.ext
    intro i
    simp only [WittVector.map_coeff, WittVector.zero_coeff]
    apply t.injective
    rw [map_zero]
    have he := DFunLike.congr_fun hft ((w : WittVector p A).coeff i)
    change ρB (f ((w : WittVector p A).coeff i)) = t (ρA ((w : WittVector p A).coeff i)) at he
    rw [← he, show f ((w : WittVector p A).coeff i) = 0 from hc i, map_zero]
  have ht := (wittCharPRestrictedSubring_mem_iff p A k ρA hA N hN (w : WittVector p A)).mp w.property
  simpa only [hz, map_zero, sub_zero] using! ht

/-- Every finite-support Witt vector in the underlying kernel is in the actual restricted kernel. -/
theorem wittCharPRestrictedMap_kernel_of_coeff_finite (w : WittVector p A)
    (hc : ∀ i, w.coeff i ∈ RingHom.ker f)
    (ht : ∃ T : ℕ, ∀ i ≥ T, w.coeff i = 0) :
    ∃ z : (wittCharPRestrictedSubring p A k ρA hA N hN), (z : WittVector p A) = w ∧ z ∈ RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) := by
  have hz : WittVector.map ρA w = 0 := by
    apply WittVector.ext
    intro i
    simp only [WittVector.map_coeff, WittVector.zero_coeff]
    apply t.injective
    rw [map_zero]
    have he := DFunLike.congr_fun hft (w.coeff i)
    change ρB (f (w.coeff i)) = t (ρA (w.coeff i)) at he
    rw [← he, show f (w.coeff i) = 0 from hc i, map_zero]
  have hmem : w ∈ (wittCharPRestrictedSubring p A k ρA hA N hN) := by
    apply (wittCharPRestrictedSubring_mem_iff p A k ρA hA N hN w).mpr
    simpa only [hz, map_zero, sub_zero] using! ht
  refine ⟨⟨w,hmem⟩, rfl, ?_⟩
  exact (wittCharPRestrictedMap_kernel_coeff_iff p A k B l ρA hA ρB hB N M hN hM f t hft ⟨w,hmem⟩).mpr hc

include hft in
/-- The underlying test-map kernel is contained in the nilpotent residue kernel. -/
theorem wittCharPTestMap_kernel_le_residue : RingHom.ker f ≤ RingHom.ker ρA := by
  intro a ha
  apply t.injective
  rw [map_zero]
  have he := DFunLike.congr_fun hft a
  change ρB (f a) = t (ρA a) at he
  rw [← he, show f a = 0 from ha, map_zero]

include hft in
/-- Relative restricted Witt vectors belong to the actual constructed subring. -/
theorem wittCharPRestrictedRelative_mem (w : WittVector p A)
    (hw : w ∈ wittRestrictedIdeal p A (RingHom.ker f)) : w ∈ (wittCharPRestrictedSubring p A k ρA hA N hN) := by
  have hk : RingHom.ker f ≤ RingHom.ker ρA := wittCharPTestMap_kernel_le_residue A k B l ρA ρB f t hft
  have hn : (RingHom.ker f)^N = ⊥ := by
    apply le_antisymm
    · exact (pow_le_pow_left' hk N).trans (le_of_eq hN)
    · exact bot_le
  have ht := wittRestrictedIdeal_nilpotent_finite_support p A (RingHom.ker f) N hn w hw
  have hz : WittVector.map ρA w = 0 := by
    apply WittVector.ext
    intro i
    simp only [WittVector.map_coeff, WittVector.zero_coeff]
    exact hk (hw.1 i)
  apply (wittCharPRestrictedSubring_mem_iff p A k ρA hA N hN w).mpr
  simpa only [hz, map_zero, sub_zero] using! ht


/-- Literal additive comparison with the relative finite-support restricted Witt ideal. -/
def wittCharPRestrictedRelativeKernelEquiv :
    RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) ≃+ wittRestrictedIdeal p A (RingHom.ker f) where
  toFun z := ⟨((z : (wittCharPRestrictedSubring p A k ρA hA N hN)) : WittVector p A),
    wittRestrictedIdeal_mem_of_finite_support p A (RingHom.ker f) _
      ((wittCharPRestrictedMap_kernel_coeff_iff p A k B l ρA hA ρB hB N M hN hM f t hft z).mp z.property)
      (wittCharPRestrictedMap_kernel_finite_support p A k B l ρA hA ρB hB N M hN hM f t hft z z.property)⟩
  invFun z := ⟨⟨z, wittCharPRestrictedRelative_mem p A k B l ρA hA ρB N hN f t hft z z.property⟩,
    (wittCharPRestrictedMap_kernel_coeff_iff p A k B l ρA hA ρB hB N M hN hM f t hft _).mpr z.property.1⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    rfl
  map_add' x y := by
    apply Subtype.ext
    rfl

theorem wittCharPRestrictedRelativeKernelEquiv_coe (z : RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) :
    (wittCharPRestrictedRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft z : WittVector p A) = ((z : (wittCharPRestrictedSubring p A k ρA hA N hN)) : WittVector p A) := rfl

theorem wittCharPRestrictedRelativeKernelEquiv_symm_coe (z : wittRestrictedIdeal p A (RingHom.ker f)) :
    (((wittCharPRestrictedRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft).symm z : (wittCharPRestrictedSubring p A k ρA hA N hN)) : WittVector p A) = z := rfl

end VasiuICM
