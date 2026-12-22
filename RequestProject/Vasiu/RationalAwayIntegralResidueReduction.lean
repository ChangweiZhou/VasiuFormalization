import RequestProject.Vasiu.RationalAwayIntegralResidueKernel

/-! Divisibility reduction compatibility for the literal CRT maps. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

theorem rationalAwayIntegralResidue_reduce (p : ℕ) (hp : p.Prime)
    (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (hnp : Nat.Coprime n p) (hmp : Nat.Coprime m p) (hnm : n ∣ m)
    (x : RationalAwayFromPIntegralProduct p) :
    ZMod.castHom hnm (ZMod n) (rationalAwayIntegralResidue p hp m hm hmp x) =
      rationalAwayIntegralResidue p hp n hn hnp x := by
  letI : NeZero m := ⟨hm⟩
  let r := rationalAwayIntegralResidue p hp m hm hmp x
  have hz : rationalAwayIntegralResidue p hp m hm hmp
      (x - (r.val : RationalAwayFromPIntegralProduct p)) = 0 := by
    simp only [map_sub,map_natCast,ZMod.natCast_zmod_val]
    exact sub_self r
  have hd := (rationalAwayIntegralResidue_eq_zero_iff_dvd p hp m hm hmp _).mp hz
  have hnm' : (n : RationalAwayFromPIntegralProduct p) ∣
      (m : RationalAwayFromPIntegralProduct p) := by
    obtain ⟨c,rfl⟩ := hnm
    exact ⟨(c : RationalAwayFromPIntegralProduct p),Nat.cast_mul _ _⟩
  have hz' := (rationalAwayIntegralResidue_eq_zero_iff_dvd p hp n hn hnp _).mpr
    (hnm'.trans hd)
  rw [map_sub,map_natCast] at hz'
  calc
    ZMod.castHom hnm (ZMod n) r = ZMod.castHom hnm (ZMod n) (r.val : ZMod m) :=
      congrArg _ (ZMod.natCast_zmod_val r).symm
    _ = (r.val : ZMod n) := map_natCast _ _
    _ = rationalAwayIntegralResidue p hp n hn hnp x := (sub_eq_zero.mp hz').symm

theorem rationalAwayIntegralResidue_reduce_hom (p : ℕ) (hp : p.Prime)
    (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (hnp : Nat.Coprime n p) (hmp : Nat.Coprime m p) (hnm : n ∣ m) :
    (ZMod.castHom hnm (ZMod n)).comp (rationalAwayIntegralResidue p hp m hm hmp) =
      rationalAwayIntegralResidue p hp n hn hnp := by
  ext x
  exact rationalAwayIntegralResidue_reduce p hp n m hn hm hnp hmp hnm x

end VasiuICM
#print axioms VasiuICM.rationalAwayIntegralResidue_reduce
#print axioms VasiuICM.rationalAwayIntegralResidue_reduce_hom
