import RequestProject.Reuse.WittNilpotentKernelFrobenius
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Ring.Aut

/-! Frobenius-divided residue sections for characteristic-p nilpotent thickenings. -/
noncomputable section
universe uA uK
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]

/-- The actual residue-map Witt kernel is killed using ideal nilpotence, not a supplied operator bound. -/
theorem wittResidueKernel_frobeniusPower_zero (ρ : A →+* k)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
    (w : WittVector p A) (hw : WittVector.map ρ w = 0) :
    ((WittVector.frobenius : WittVector p A →+* WittVector p A) ^ N) w = 0 := by
  have hq : WittVector.map (Ideal.Quotient.mk (RingHom.ker ρ)) w = 0 := by
    apply WittVector.ext
    intro i
    rw [WittVector.map_coeff, WittVector.zero_coeff]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change ρ (w.coeff i) = 0
    have h := congrArg (fun z : WittVector p k => z.coeff i) hw
    simpa only [WittVector.map_coeff, WittVector.zero_coeff] using! h
  exact wittQuotientKernel_frobenius_iterate_zero p A (RingHom.ker ρ) N hN w hq

/-- Frobenius power descends through the actual surjective Witt residue map. -/
def wittResidueFrobeniusDesc (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) :
    WittVector p k →+* WittVector p A :=
  RingHom.liftOfSurjective (WittVector.map ρ) (WittVector.map_surjective ρ hρ)
    ⟨(WittVector.frobenius : WittVector p A →+* WittVector p A) ^ N,
      fun w hw => wittResidueKernel_frobeniusPower_zero p A k ρ N hN w hw⟩

/-- Descent evaluates on every original Witt lift by its literal Frobenius power. -/
theorem wittResidueFrobeniusDesc_lift (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (w : WittVector p A) :
    wittResidueFrobeniusDesc p A k ρ hρ N hN (WittVector.map ρ w) =
      ((WittVector.frobenius : WittVector p A →+* WittVector p A) ^ N) w :=
  RingHom.liftOfSurjective_comp_apply ..

/-- The perfect residue Frobenius power is the literal image of ambient Frobenius power. -/
theorem wittResidue_frobeniusPower (ρ : A →+* k) (N : ℕ) (w : WittVector p A) :
    WittVector.map ρ (((WittVector.frobenius : WittVector p A →+* WittVector p A) ^ N) w) =
      ((WittVector.frobeniusEquiv p k) ^ N) (WittVector.map ρ w) := by
  simp only [RingHom.coe_pow, RingAut.coe_pow]
  apply WittVector.ext
  intro i
  change ρ (((WittVector.frobenius^[N]) w).coeff i) =
    ((WittVector.frobenius^[N]) (WittVector.map ρ w)).coeff i
  simp only [WittVector.iterate_frobenius_coeff, WittVector.map_coeff, map_pow]

/-- Divide by residue Frobenius before descending: this constructs a ring map without chosen-lift laws. -/
def wittCharPResidueSection (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) :
    WittVector p k →+* WittVector p A :=
  (wittResidueFrobeniusDesc p A k ρ hρ N hN).comp
    (((WittVector.frobeniusEquiv p k) ^ N).symm.toRingHom)

/-- Every Frobenius-divided lift gives the same constructed value. -/
theorem wittCharPResidueSection_lift (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (w : WittVector p A) :
    wittCharPResidueSection p A k ρ hρ N hN
        (((WittVector.frobeniusEquiv p k) ^ N) (WittVector.map ρ w)) =
      ((WittVector.frobenius : WittVector p A →+* WittVector p A) ^ N) w := by
  change wittResidueFrobeniusDesc p A k ρ hρ N hN
    (((WittVector.frobeniusEquiv p k) ^ N).symm
      (((WittVector.frobeniusEquiv p k) ^ N) (WittVector.map ρ w))) = _
  rw [RingEquiv.symm_apply_apply]
  exact wittResidueFrobeniusDesc_lift p A k ρ hρ N hN w

/-- The constructed ring map is an actual section of the original Witt residue map. -/
theorem wittCharPResidueSection_splitting (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) :
    (WittVector.map ρ).comp (wittCharPResidueSection p A k ρ hρ N hN) =
      RingHom.id (WittVector p k) := by
  apply RingHom.ext
  intro x
  obtain ⟨w, hw⟩ := (WittVector.map_surjective ρ hρ)
    (((WittVector.frobeniusEquiv p k) ^ N).symm x)
  have hx : ((WittVector.frobeniusEquiv p k) ^ N) (WittVector.map ρ w) = x := by
    rw [hw, RingEquiv.apply_symm_apply]
  change WittVector.map ρ (wittCharPResidueSection p A k ρ hρ N hN x) = x
  rw [← hx, wittCharPResidueSection_lift, wittResidue_frobeniusPower]
end VasiuICM
