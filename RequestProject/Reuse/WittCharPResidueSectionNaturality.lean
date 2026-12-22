import RequestProject.Reuse.WittCharPResidueSectionCanonical

/-! Naturality of the constructed characteristic-p residue sections across changing perfect residue fields. -/
noncomputable section
universe uA uB uK uL
namespace VasiuICM

private theorem wittMap_frobenius_charP
    (p : ℕ) [Fact p.Prime] (A : Type uA) (B : Type uB)
    [CommRing A] [CommRing B] [CharP A p] [CharP B p]
    (f : A →+* B) (w : WittVector p A) :
    WittVector.map f (WittVector.frobenius w) =
      WittVector.frobenius (WittVector.map f w) := by
  apply WittVector.ext
  intro i
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius_charP, map_pow]

/-- A perfect-source Frobenius lift is unique across the actual nilpotent residue kernel. -/
theorem wittCharP_perfectLift_unique
    (p : ℕ) [Fact p.Prime]
    (B : Type uB) [CommRing B] [CharP B p]
    (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
    (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
    (ρ : B →+* l) (M : ℕ) (hM : (RingHom.ker ρ) ^ M = ⊥)
    (s t : WittVector p k →+* WittVector p B)
    (hs : ∀ x, s (WittVector.frobenius x) = WittVector.frobenius (s x))
    (ht : ∀ x, t (WittVector.frobenius x) = WittVector.frobenius (t x))
    (hres : (WittVector.map ρ).comp s = (WittVector.map ρ).comp t) : s = t := by
  apply RingHom.ext
  intro x
  let e := WittVector.frobeniusEquiv p k
  let F : WittVector p B →+* WittVector p B := WittVector.frobenius
  obtain ⟨y, rfl⟩ := (e ^ M).surjective x
  have hz : WittVector.map ρ (s y - t y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact RingHom.congr_fun hres y
  have hk := wittResidueKernel_frobeniusPower_zero p B l ρ M hM (s y - t y) hz
  have heq : (F ^ M) (s y) = (F ^ M) (t y) := by
    change (F ^ M) (s y - t y) = 0 at hk
    rw [map_sub, sub_eq_zero] at hk
    exact hk
  have hss : Function.Semiconj s (e : WittVector p k → WittVector p k)
      (F : WittVector p B → WittVector p B) := hs
  have htt : Function.Semiconj t (e : WittVector p k → WittVector p k)
      (F : WittVector p B → WittVector p B) := ht
  have hi : s ((e ^ M) y) = (F ^ M) (s y) := by
    simpa only [RingAut.coe_pow, RingHom.coe_pow] using! hss.iterate_right M y
  have hj : t ((e ^ M) y) = (F ^ M) (t y) := by
    simpa only [RingAut.coe_pow, RingHom.coe_pow] using! htt.iterate_right M y
  exact hi.trans (heq.trans hj.symm)

/-- A commutative residue square forces naturality of the actual constructed sections. -/
theorem wittCharPResidueSection_naturality
    (p : ℕ) [Fact p.Prime]
    (A : Type uA) [CommRing A] [CharP A p]
    (B : Type uB) [CommRing B] [CharP B p]
    (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
    (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
    (ρA : A →+* k) (hA : Function.Surjective ρA)
    (ρB : B →+* l) (hB : Function.Surjective ρB)
    (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
    (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA) :
    (WittVector.map f).comp (wittCharPResidueSection p A k ρA hA N hN) =
      (wittCharPResidueSection p B l ρB hB M hM).comp (WittVector.map t) := by
  have hW (w : WittVector p A) :
      WittVector.map ρB (WittVector.map f w) = WittVector.map t (WittVector.map ρA w) := by
    apply WittVector.ext
    intro i
    simp only [WittVector.map_coeff]
    exact RingHom.congr_fun hft (w.coeff i)
  apply wittCharP_perfectLift_unique p B k l ρB M hM
  · intro x
    change WittVector.map f (wittCharPResidueSection p A k ρA hA N hN (WittVector.frobenius x)) =
      WittVector.frobenius (WittVector.map f (wittCharPResidueSection p A k ρA hA N hN x))
    rw [wittCharPResidueSection_frobenius, wittMap_frobenius_charP]
  · intro x
    change wittCharPResidueSection p B l ρB hB M hM (WittVector.map t (WittVector.frobenius x)) =
      WittVector.frobenius (wittCharPResidueSection p B l ρB hB M hM (WittVector.map t x))
    rw [wittMap_frobenius_charP, wittCharPResidueSection_frobenius]
  · apply RingHom.ext
    intro x
    change WittVector.map ρB (WittVector.map f (wittCharPResidueSection p A k ρA hA N hN x)) =
      WittVector.map ρB (wittCharPResidueSection p B l ρB hB M hM (WittVector.map t x))
    rw [hW]
    have ha := RingHom.congr_fun (wittCharPResidueSection_splitting p A k ρA hA N hN) x
    have hb := RingHom.congr_fun (wittCharPResidueSection_splitting p B l ρB hB M hM)
      (WittVector.map t x)
    change WittVector.map ρA (wittCharPResidueSection p A k ρA hA N hN x) = x at ha
    change WittVector.map ρB (wittCharPResidueSection p B l ρB hB M hM (WittVector.map t x)) =
      WittVector.map t x at hb
    rw [ha, hb]
end VasiuICM
