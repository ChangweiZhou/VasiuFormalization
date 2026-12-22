import RequestProject.Vasiu.PeriodArbitraryLevelTorsion
import RequestProject.Vasiu.PositiveDiagonalPeriodLattice

/-! Literal finite enumeration of the actual complex point kernel. This is
used to cover the scheme kernel only after its original sections are proved
open; it does not assert scheme reducedness or degree from point cardinality. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass
variable (J : HodgeDomain) (d : ℕ) (hd : 0 < d)

def positiveDiagonalFiniteKernelLabel (k : Fin d) : (model J).toAffine.Point :=
  uniformizationAddHom J ((k.val:ℂ)/(d:ℂ))

include hd in
theorem positiveDiagonalFiniteKernelLabel_injective :
    Function.Injective (positiveDiagonalFiniteKernelLabel J d) := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  intro i j hij
  have h : periodLevelPoint J d i.val 0 = periodLevelPoint J d j.val 0 := by
    simpa only [periodLevelPoint,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero] using! hij
  have hdiv := ((periodLevelPoint_eq_iff J d hd _ _ _ _).mp h).1
  have hmod : (i.val : ZMod d) = (j.val : ZMod d) := by
    apply sub_eq_zero.mp
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((i.val:ℤ)-(j.val:ℤ)) d).mpr hdiv
    simpa using! hz
  have hv := congrArg ZMod.val hmod
  apply Fin.ext
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using! hv

include hd in
theorem positiveDiagonalFiniteKernelLabel_exhaustive (P : (model J).toAffine.Point) :
    positiveDiagonalPeriodCurvePointHom J d hd P = 0 ↔
      ∃ k : Fin d, P = positiveDiagonalFiniteKernelLabel J d k := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  constructor
  · intro h
    obtain ⟨m,hm⟩ := (positiveDiagonalPeriodCurvePointHom_kernel J d hd P).mp h
    let k : Fin d := ⟨(m:ZMod d).val,ZMod.val_lt _⟩
    have hp : m • uniformizationAddHom J (1/(d:ℂ)) = periodLevelPoint J d m 0 := by
      rw [← map_zsmul]
      unfold periodLevelPoint
      congr 1
      simp only [Int.cast_zero,zero_mul,add_zero,zsmul_eq_mul]
      ring
    have hc : periodLevelPoint J d (k.val:ℤ) 0 = periodLevelPoint J d m 0 := by
      apply periodLevelPoint_congr J d hd
      · simp [k]
      · rfl
    refine ⟨k,?_⟩
    rw [hm,hp,← hc]
    simp only [periodLevelPoint,positiveDiagonalFiniteKernelLabel,Int.cast_natCast,
      Int.cast_zero,zero_mul,add_zero]
  · rintro ⟨k,rfl⟩
    rw [positiveDiagonalFiniteKernelLabel,positiveDiagonalPeriodCurvePointHom_uniformization,
      uniformizationAddHom_eq_zero_iff]
    have hdC : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    have he : (d:ℂ)*((k.val:ℂ)/(d:ℂ)) = (k.val:ℂ) := by field_simp [hdC]
    rw [he]
    exact (periodLattice_mem_iff _ _).mpr ⟨k.val,0,by simp⟩

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalFiniteKernelLabel_injective
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalFiniteKernelLabel_exhaustive
