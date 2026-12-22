import RequestProject.Reuse.WittRestrictedIdeal
import RequestProject.Reuse.WittTeichmullerShiftDecomposition

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittIdealRestricted_teichmuller (J : Ideal A) (a : A) (ha : a ∈ J) :
    wittIdealRestricted p A J (WittVector.teichmuller p a) := by
  constructor
  · intro n
    cases n with
    | zero => exact ha
    | succ n => simpa only [WittVector.teichmuller_coeff_pos p a _ (Nat.succ_pos n)] using! J.zero_mem
  · intro N
    refine ⟨1, ?_⟩
    intro n hn
    simpa only [WittVector.teichmuller_coeff_pos p a n hn] using! (J^N).zero_mem

theorem wittIdealRestricted_shift (J : Ideal A) (w : WittVector p A)
    (hw : wittIdealRestricted p A J w) : wittIdealRestricted p A J (w.shift 1) := by
  constructor
  · intro n
    exact hw.1 (1+n)
  · intro N
    obtain ⟨M,hM⟩ := hw.2 N
    refine ⟨M, ?_⟩
    intro n hn
    exact hM (1+n) (by omega)

theorem wittIdealRestricted_verschiebung (J : Ideal A) (w : WittVector p A)
    (hw : wittIdealRestricted p A J w) : wittIdealRestricted p A J (WittVector.verschiebung w) := by
  constructor
  · intro n
    cases n with
    | zero => exact J.zero_mem
    | succ n => exact hw.1 n
  · intro N
    obtain ⟨M,hM⟩ := hw.2 N
    refine ⟨M+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n => exact hM n (by omega)

theorem wittIdealRestricted_frobenius (hp : IsRegular (p:A)) (J : Ideal A)
    (w : WittVector p A) (hw : wittIdealRestricted p A J w) :
    wittIdealRestricted p A J (WittVector.frobenius w) := by
  have he := congrArg (WittVector.frobenius (p := p) (R := A))
    (wittTeichmuller_shift_decomposition p A w)
  rw [map_add, wittFrobenius_teichmuller_regular p A hp, WittVector.frobenius_verschiebung] at he
  rw [← he]
  exact wittIdealRestricted_add p A J _ _
    (wittIdealRestricted_teichmuller p A J _ (J.pow_mem_of_mem (hw.1 0) p (Fact.out : p.Prime).pos))
    (wittIdealRestricted_mul p A J _ _ (wittIdealRestricted_shift p A J w hw))

end VasiuICM
