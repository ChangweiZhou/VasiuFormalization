import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Group

/-! Exact group cancellation for same-degree double-coset independence. -/
namespace VasiuICM

theorem groupDoubleCoset_intertwining {G H : Type*} [Group G] [Group H]
    (F : G →* H) (T : H) (a b c d : G)
    (h : T * F (a⁻¹*c) = F (b*d⁻¹) * T) :
    F a * T⁻¹ * F b = F c * T⁻¹ * F d := by
  have hh := congrArg (fun z => F a * T⁻¹ * z * T⁻¹ * F d) h
  simp only [map_mul,map_inv] at hh
  group at hh
  simpa only [zpow_neg_one] using! hh.symm

end VasiuICM
#print axioms VasiuICM.groupDoubleCoset_intertwining
