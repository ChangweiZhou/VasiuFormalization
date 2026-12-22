import RequestProject.Reuse.WittCharPRestrictedOperators
import RequestProject.Reuse.WittKernelDividedFrobenius

/-! Inverse Verschiebung on the native zero-head ideal of characteristic-p restricted Witt rings. -/
noncomputable section
universe uA uK
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN

/-- Reflection uses the constructed section, not an odd-prime defect argument. -/
theorem wittCharPRestrictedSubring_verschiebung_reflect
    (w : WittVector p A) (hw : WittVector.verschiebung w ∈ B) : w ∈ B := by
  obtain ⟨a, ha⟩ := hw
  have hae := wittSectionRestricted_witness p A k ρ
    (wittCharPResidueSection p A k ρ hρ N hN)
    (wittCharPResidueSection_splitting p A k ρ hρ N hN) _ a ha
  rw [WittVector.map_verschiebung] at hae
  subst a
  refine ⟨WittVector.map ρ w, ?_⟩
  rw [wittCharPResidueSection_verschiebung, ← map_sub] at ha
  have ht := wittIdealRestricted_shift p A (RingHom.ker ρ) _ ha
  have he : (WittVector.verschiebung
      (w - wittCharPResidueSection p A k ρ hρ N hN (WittVector.map ρ w))).shift 1 =
      w - wittCharPResidueSection p A k ρ hρ N hN (WittVector.map ρ w) := by
    apply WittVector.ext
    intro i
    simp only [WittVector.shift_coeff, Nat.add_comm 1 i, WittVector.verschiebung_coeff_succ]
  rwa [he] at ht

def wittCharPRestrictedConstantCoeff : B →+* A :=
  (WittVector.constantCoeff : WittVector p A →+* A).comp (wittCharPRestrictedSubring p A k ρ hρ N hN).subtype
local notation "I" => RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)

def wittCharPRestrictedKernelToFull (z : I) :
    RingHom.ker (WittVector.constantCoeff : WittVector p A →+* A) :=
  ⟨((z : B) : WittVector p A), by
    simpa only [RingHom.mem_ker, wittCharPRestrictedConstantCoeff, RingHom.comp_apply,
      Subring.subtype_apply] using z.property⟩

theorem wittCharPRestrictedKernelTail_mem (z : I) :
    wittKernelTail p A (wittCharPRestrictedKernelToFull p A k ρ hρ N hN z) ∈ B := by
  apply wittCharPRestrictedSubring_verschiebung_reflect p A k ρ hρ N hN
  rw [wittKernelTail_verschiebung]
  exact (z : B).property

/-- The actual full-Witt divided Frobenius restricted with the native ideal scalar action. -/
def wittCharPRestrictedDividedFrobenius :
    I →ₛₗ[wittCharPRestrictedFrobenius p A k ρ hρ N hN] B where
  toFun z := ⟨wittKernelTail p A (wittCharPRestrictedKernelToFull p A k ρ hρ N hN z),
    wittCharPRestrictedKernelTail_mem p A k ρ hρ N hN z⟩
  map_add' z w := by
    apply Subtype.ext
    exact (wittKernelDividedFrobenius p A).map_add
      (wittCharPRestrictedKernelToFull p A k ρ hρ N hN z)
      (wittCharPRestrictedKernelToFull p A k ρ hρ N hN w)
  map_smul' a z := by
    apply Subtype.ext
    exact (wittKernelDividedFrobenius p A).map_smulₛₗ
      (a : WittVector p A) (wittCharPRestrictedKernelToFull p A k ρ hρ N hN z)

theorem wittCharPRestrictedDividedFrobenius_coe (z : I) :
    (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN z : WittVector p A) =
      wittKernelDividedFrobenius p A
        (wittCharPRestrictedKernelToFull p A k ρ hρ N hN z) := rfl

def wittCharPRestrictedVElement (w : B) : I :=
  ⟨wittCharPRestrictedVerschiebung p A k ρ hρ N hN w, by
    change (WittVector.verschiebung (w : WittVector p A)).coeff 0 = 0
    exact WittVector.verschiebung_coeff_zero _⟩

theorem wittCharPRestrictedDividedFrobenius_verschiebung (z : I) :
    wittCharPRestrictedVerschiebung p A k ρ hρ N hN
      (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN z) = (z : B) := by
  apply Subtype.ext
  exact wittKernelDividedFrobenius_verschiebung p A
    (wittCharPRestrictedKernelToFull p A k ρ hρ N hN z)

theorem wittCharPRestrictedDividedFrobenius_VElement (w : B) :
    wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN
      (wittCharPRestrictedVElement p A k ρ hρ N hN w) = w := by
  apply Subtype.ext
  apply WittVector.verschiebung_injective
  exact wittKernelDividedFrobenius_verschiebung p A
    (wittCharPRestrictedKernelToFull p A k ρ hρ N hN
      (wittCharPRestrictedVElement p A k ρ hρ N hN w))

theorem wittCharPRestrictedDividedFrobenius_relation (z : I) :
    wittCharPRestrictedFrobenius p A k ρ hρ N hN (z : B) =
      (p : B) * wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN z := by
  have he := congrArg (wittCharPRestrictedFrobenius p A k ρ hρ N hN)
    (wittCharPRestrictedDividedFrobenius_verschiebung p A k ρ hρ N hN z)
  rw [(wittCharPRestricted_frobenius_verschiebung p A k ρ hρ N hN _).1] at he
  exact he.symm.trans (mul_comm _ _)

theorem wittCharPRestrictedDividedFrobenius_VOne :
    wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN
      (wittCharPRestrictedVElement p A k ρ hρ N hN 1) = 1 :=
  wittCharPRestrictedDividedFrobenius_VElement p A k ρ hρ N hN 1

theorem wittCharPRestrictedDividedFrobenius_span_range :
    Submodule.span B (Set.range (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN)) = ⊤ := by
  apply top_unique
  intro a ha
  have h1 : (1 : B) ∈ Submodule.span B
      (Set.range (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN)) :=
    Submodule.subset_span ⟨wittCharPRestrictedVElement p A k ρ hρ N hN 1,
      wittCharPRestrictedDividedFrobenius_VOne p A k ρ hρ N hN⟩
  simpa only [smul_eq_mul, mul_one] using!
    (Submodule.span B (Set.range (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN))).smul_mem a h1
end VasiuICM
