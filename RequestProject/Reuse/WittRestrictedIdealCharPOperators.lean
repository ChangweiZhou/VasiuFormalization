import RequestProject.Reuse.WittRestrictedIdealMap
import RequestProject.Reuse.WittRestrictedShiftFrobenius
import RequestProject.Reuse.WittKernelDividedFrobenius
noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
  (J : Ideal A)

def wittRestrictedIdealCharPFrobenius [CharP A p] (z : wittRestrictedIdeal p A J) :
    wittRestrictedIdeal p A J := by
  refine ⟨WittVector.frobenius (z : WittVector p A), ?_⟩
  rw [WittVector.frobenius_eq_map_frobenius]
  apply wittRestrictedIdeal_map p A A (_root_.frobenius A p) J J _ _ z.property
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  exact J.pow_mem_of_mem ha p (Fact.out : p.Prime).pos

theorem wittRestrictedIdealCharPFrobenius_coe [CharP A p] (z : wittRestrictedIdeal p A J) :
    (wittRestrictedIdealCharPFrobenius p A J z : WittVector p A) = WittVector.frobenius (z : WittVector p A) := by
  rfl

theorem wittRestrictedIdealCharPFrobenius_coeff [CharP A p] (z : wittRestrictedIdeal p A J) (i : ℕ) :
    (wittRestrictedIdealCharPFrobenius p A J z : WittVector p A).coeff i = (z : WittVector p A).coeff i ^ p := by
  exact WittVector.coeff_frobenius_charP p (z : WittVector p A) i

def wittRestrictedIdealZeroHeadDivided (z : wittRestrictedIdeal p A J) (h0 : (z : WittVector p A).coeff 0 = 0) :
    wittRestrictedIdeal p A J := by
  refine ⟨wittKernelDividedFrobenius p A ⟨(z : WittVector p A), h0⟩, ?_⟩
  have he : wittKernelDividedFrobenius p A ⟨(z : WittVector p A), h0⟩ = (z : WittVector p A).shift 1 := by
    apply WittVector.ext
    intro i
    change (z : WittVector p A).coeff (i+1) = _
    rw [WittVector.shift_coeff, Nat.add_comm 1 i]
  rw [he]
  exact wittIdealRestricted_shift p A J z z.property

theorem wittRestrictedIdealZeroHeadDivided_coe (z : wittRestrictedIdeal p A J) (h0 : (z : WittVector p A).coeff 0 = 0) :
    (wittRestrictedIdealZeroHeadDivided p A J z h0 : WittVector p A) = wittKernelDividedFrobenius p A ⟨(z : WittVector p A), h0⟩ := by
  rfl

theorem wittRestrictedIdealZeroHeadDivided_coeff (z : wittRestrictedIdeal p A J) (h0 : (z : WittVector p A).coeff 0 = 0) (i : ℕ) :
    (wittRestrictedIdealZeroHeadDivided p A J z h0 : WittVector p A).coeff i = (z : WittVector p A).coeff (i+1) := by
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittRestrictedIdealCharPFrobenius
#print axioms VasiuICM.wittRestrictedIdealCharPFrobenius
#check @VasiuICM.wittRestrictedIdealCharPFrobenius_coe
#print axioms VasiuICM.wittRestrictedIdealCharPFrobenius_coe
#check @VasiuICM.wittRestrictedIdealCharPFrobenius_coeff
#print axioms VasiuICM.wittRestrictedIdealCharPFrobenius_coeff
#check @VasiuICM.wittRestrictedIdealZeroHeadDivided
#print axioms VasiuICM.wittRestrictedIdealZeroHeadDivided
#check @VasiuICM.wittRestrictedIdealZeroHeadDivided_coe
#print axioms VasiuICM.wittRestrictedIdealZeroHeadDivided_coe
#check @VasiuICM.wittRestrictedIdealZeroHeadDivided_coeff
#print axioms VasiuICM.wittRestrictedIdealZeroHeadDivided_coeff
