import RequestProject.Vasiu.AwayIntegralCyclicGroundIntertwining
import RequestProject.Vasiu.GroupDoubleCosetIntertwining

/-! Same-degree double-coset independence in the actual original-ground
automorphism group. The outgoing cyclic automorphism represents D_d inverse. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (d : ℕ) (hd : 2 ≤ d)
variable (hu : IsUnit (d : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (a b c e : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
local notation "R" => ReflexPrimeDatum.localRing (basePrime p hp)
local notation "H" => awayIntegralLevelMatrixHom p hp
local notation "F" => awayIntegralLevelOriginalLimitAction p hp hp5

def awayCyclicOriginalLimitAut :
    Aut (Over.mk (originalPrescribedDrinfeldLimitBase R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))))) :=
  Aut.of (originalCyclicOutgoingLimitOverIso R d hd hu)
local notation "T" => awayCyclicOriginalLimitAut p hp d hd hu

theorem awayIntegralCyclic_sameDegree_doubleCoset
    (h : (H a).val.val * weightedDiagonalTwo d * (H b).val.val =
      (H c).val.val * weightedDiagonalTwo d * (H e).val.val) :
    F a * T⁻¹ * F b =
      F c * T⁻¹ * F e := by
  apply groupDoubleCoset_intertwining F T a b c e
  have hm : weightedDiagonalTwo d * (H (b*e⁻¹)).val.val =
      (H (a⁻¹*c)).val.val * weightedDiagonalTwo d := by
    have hh := congrArg (fun M => (H a⁻¹).val.val * M * (H e⁻¹).val.val) h
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      Units.val_mul, Units.val_inv_eq_inv_val] at hh ⊢
    have hcancel (M : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) :
        (H a).val⁻¹.val * ((H a).val.val * M) = M := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    simpa only [mul_assoc, Units.inv_mul, Units.mul_inv, one_mul, mul_one, hcancel] using! hh
  exact Aut.ext (awayIntegralCyclic_groundIntertwining p hp hp5 d hd hu (a⁻¹*c) (b*e⁻¹) hm)

end VasiuICM
#print axioms VasiuICM.awayIntegralCyclic_sameDegree_doubleCoset
