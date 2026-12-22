import RequestProject.Reuse.WittCoordinateIntersectionDivided

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local instance coordinateOverlapDomain : IsDomain S := wittFinTwo_isDomain p k

theorem wittCoordinateQuotient_mem_image_iff (n : ℕ) (f : S) :
    Ideal.Quotient.mk (J^(n+1)) f ∈ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n) ↔ f ∈ J^n := by
  constructor
  · intro hf
    obtain ⟨b,hb,he⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hf
    have hd : f-b ∈ J^(n+1) := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,he,sub_self])
    have hd' : f-b ∈ J^n := (Ideal.pow_le_pow_right (Nat.le_succ n)) hd
    simpa only [sub_add_cancel] using! (J^n).add_mem hd' hb
  · exact Ideal.mem_map_of_mem _

theorem wittCoordinateQuotient_overlap_divided_zero (n : ℕ) (hn : 1 ≤ n)
    (z : Ideal.span {Ideal.Quotient.mk (J^(n+1)) E})
    (hz : (z : S ⧸ J^(n+1)) ∈ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)) :
    (wittCoordinateQuotientFrameData p k (n+1)).divided z = 0 := by
  let c := wittCoordinateQuotientRelationCoordinate p k (n+1)
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (c.symm z)
  let w := principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k) b
  have hw : wittCoordinateQuotientIdealElement p k (n+1) w = z := by
    change c (Ideal.Quotient.mk (J^(n+1)) ((principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k)).symm w)) = z
    dsimp only [w]
    rw [LinearEquiv.symm_apply_apply,hb,LinearEquiv.apply_symm_apply]
  have hwm : (w : S) ∈ J^n := by
    apply (wittCoordinateQuotient_mem_image_iff p k n _).mp
    rw [← wittCoordinateQuotientIdealElement_coe,hw]
    exact hz
  rw [← hw,wittCoordinateQuotientFrame_projection_divided]
  exact wittCoordinateIntersection_divided_zero p k n hn w hwm

end VasiuICM
