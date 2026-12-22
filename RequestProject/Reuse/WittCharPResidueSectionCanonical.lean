import RequestProject.Reuse.WittCharPResidueSection

/-! Frobenius compatibility and independence of the nilpotence exponent for the constructed residue section. -/
noncomputable section
universe uA uK
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]

/-- Frobenius compatibility follows from actual Frobenius-divided lift formulas. -/
theorem wittCharPResidueSection_frobenius
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (x : WittVector p k) :
    wittCharPResidueSection p A k ρ hρ N hN (WittVector.frobenius x) =
      WittVector.frobenius (wittCharPResidueSection p A k ρ hρ N hN x) := by
  let e := WittVector.frobeniusEquiv p k
  let f : WittVector p A →+* WittVector p A := WittVector.frobenius
  obtain ⟨w, hw⟩ := (WittVector.map_surjective ρ hρ) ((e ^ N).symm x)
  have hx : (e ^ N) (WittVector.map ρ w) = x := by
    rw [hw, RingEquiv.apply_symm_apply]
  have hmap : WittVector.map ρ (f w) = e (WittVector.map ρ w) := by
    simpa only [pow_one] using! wittResidue_frobeniusPower p A k ρ 1 w
  have he : e ((e ^ N) (WittVector.map ρ w)) =
      (e ^ N) (e (WittVector.map ρ w)) := by
    simpa only [RingAut.coe_pow] using!
      (Function.Commute.self_iterate (e : WittVector p k → WittVector p k) N
        (WittVector.map ρ w))
  change wittCharPResidueSection p A k ρ hρ N hN (e x) =
    f (wittCharPResidueSection p A k ρ hρ N hN x)
  rw [← hx, he, ← hmap, wittCharPResidueSection_lift, wittCharPResidueSection_lift]
  simpa only [RingHom.coe_pow] using!
    (Function.Commute.iterate_self (f : WittVector p A → WittVector p A) N w)

/-- The constructed section is the unique Frobenius-compatible ring section of this residue map. -/
theorem wittCharPResidueSection_unique
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
    (s : WittVector p k →+* WittVector p A)
    (hs : (WittVector.map ρ).comp s = RingHom.id (WittVector p k))
    (hF : ∀ x, s (WittVector.frobenius x) = WittVector.frobenius (s x)) :
    s = wittCharPResidueSection p A k ρ hρ N hN := by
  apply RingHom.ext
  intro x
  let e := WittVector.frobeniusEquiv p k
  let f : WittVector p A →+* WittVector p A := WittVector.frobenius
  obtain ⟨y, rfl⟩ := (e ^ N).surjective x
  have hres : WittVector.map ρ (s y) = y := RingHom.congr_fun hs y
  have hd := wittCharPResidueSection_lift p A k ρ hρ N hN (s y)
  rw [hres] at hd
  have hsem : Function.Semiconj s (e : WittVector p k → WittVector p k)
      (f : WittVector p A → WittVector p A) := hF
  have hi : s ((e ^ N) y) = (f ^ N) (s y) := by
    simpa only [RingAut.coe_pow, RingHom.coe_pow] using! hsem.iterate_right N y
  exact hi.trans hd.symm

/-- Two valid nilpotence exponents produce exactly the same ring section, without a canonicality premise. -/
theorem wittCharPResidueSection_exponent_independent
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N M : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (hM : (RingHom.ker ρ) ^ M = ⊥) :
    wittCharPResidueSection p A k ρ hρ N hN =
      wittCharPResidueSection p A k ρ hρ M hM := by
  exact wittCharPResidueSection_unique p A k ρ hρ M hM
    (wittCharPResidueSection p A k ρ hρ N hN)
    (wittCharPResidueSection_splitting p A k ρ hρ N hN)
    (wittCharPResidueSection_frobenius p A k ρ hρ N hN)
end VasiuICM
