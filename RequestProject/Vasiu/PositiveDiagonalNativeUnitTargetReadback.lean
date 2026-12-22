import RequestProject.Vasiu.PositiveDiagonalNativePeriodMorphism
import RequestProject.Vasiu.PeriodDiagonalUnitMarking

/-! Exact reduced UNIT label on the first target generator and literal
[d]-weighted outgoing second generator. Equal kernels do not erase the unit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass WeierstrassCubic IntegralMatrixReduction
local instance positiveDiagonalUnitTargetElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem periodDiagonalUnit_reduced_first (J : HodgeDomain)
    (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (u : (ZMod (d*m))ˣ) :
    periodLevelPoint J m u.val.val 0 =
      periodLevelMatrixPoint J m hm
        (diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left m d) (ZMod m)) u)) (1,0) := by
  letI : NeZero (d*m) := ⟨Nat.ne_of_gt (Nat.mul_pos hd hm)⟩
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [periodDiagonalUnit_first]
  apply periodLevelPoint_congr J m hm
  · have hu : (u.val.val : ZMod m) =
        (Units.map (ZMod.castHom (dvd_mul_left m d) (ZMod m)) u).val := by
      change (u.val.val : ZMod m) = (ZMod.castHom (dvd_mul_left m d) (ZMod m)) u.val
      rw [← map_natCast (ZMod.castHom (dvd_mul_left m d) (ZMod m)) u.val.val]
      simp
    simpa using! hu
  · rfl

namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)

 theorem unit_ordered_first (m : ℕ) (hm : 0 < m) (u : (ZMod (d*m))ˣ) :
    (affinePointToSection (model J) (periodLevelMatrixPoint J (d*m) (Nat.mul_pos hd hm)
      (diagonalUnit u) (1,0))).val ≫ M.hom =
    (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
      (periodLevelMatrixPoint (positiveDiagonalPeriodHodge J d hd) m hm
        (diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left m d) (ZMod m)) u)) (1,0))).val := by
  rw [periodDiagonalUnit_first,← periodDiagonalUnit_reduced_first _ d m hd hm u]
  unfold periodLevelPoint
  simp only [Int.cast_natCast,Int.cast_zero,zero_mul,add_zero,Nat.cast_mul]
  rw [M.uniformization]
  congr 2
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd),Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)]

 theorem unit_ordered_second (m : ℕ) (hm : 0 < m) (u : (ZMod (d*m))ˣ) :
    ((affinePointToSection (model J) (periodLevelMatrixPoint J (d*m) (Nat.mul_pos hd hm)
      (diagonalUnit u) (0,1))).val ≫ M.hom) ≫
        (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).mulByN d =
    (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
      (periodLevelMatrixPoint (positiveDiagonalPeriodHodge J d hd) m hm
        (diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left m d) (ZMod m)) u)) (0,1))).val := by
  rw [periodDiagonalUnit_second,periodDiagonalUnit_second]
  simpa only [periodLevelPoint,Int.cast_zero,Int.cast_one,zero_add,one_mul,Nat.cast_mul] using!
    M.ordered_second m hm

end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodDiagonalUnit_reduced_first
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.unit_ordered_first
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.unit_ordered_second
