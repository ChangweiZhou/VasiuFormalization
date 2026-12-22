import RequestProject.Vasiu.PositiveDiagonalPeriodTraceIdentity

/-! The actual finite translated pole locus is exactly
the inverse image of the target lattice. This discharges the analytic target
nonpole condition once the common affine open avoids every translated pole. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice

 theorem positiveDiagonalPeriod_target_not_mem_of_all_shifts
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d) (z : ℂ)
    (hz : ∀ k : Fin d, z+(k.val:ℂ)/(d:ℂ) ∉ (periodPair J).lattice) :
    (d:ℂ)*z ∉ periodLattice (positiveDiagonalPeriodHodge J d hd) := by
  intro h
  obtain ⟨m,hm⟩ := (positiveDiagonalPeriod_lattice_preimage J d hd z).mp h
  let r : ℤ := (-m) % (d:ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrd : r < (d:ℤ) := Int.emod_lt_of_pos _ (by omega)
  let k : Fin d := ⟨r.toNat, by omega⟩
  have hk : (k.val:ℂ) = (r:ℂ) := by
    dsimp only [k]
    exact_mod_cast Int.toNat_of_nonneg hr0
  have hn : (((-m) / (d:ℤ) : ℤ):ℂ) ∈ periodLattice J :=
    (periodLattice_mem_iff J _).mpr ⟨(-m)/(d:ℤ),0,by simp⟩
  have heZ : r + (d:ℤ)*((-m)/(d:ℤ)) = -m := by
    simpa only [mul_comm] using! Int.emod_add_ediv_mul (-m) (d:ℤ)
  have heC : (r:ℂ) + (d:ℂ)*(((-m)/(d:ℤ):ℤ):ℂ) = -(m:ℂ) := by
    exact_mod_cast heZ
  have hdC : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have he : z+(k.val:ℂ)/(d:ℂ) =
      (z-(m:ℂ)/(d:ℂ)) - (((-m)/(d:ℤ):ℤ):ℂ) := by
    rw [hk]
    field_simp [hdC]
    linear_combination heC
  apply hz k
  rw [he]
  exact sub_mem hm hn

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriod_target_not_mem_of_all_shifts
