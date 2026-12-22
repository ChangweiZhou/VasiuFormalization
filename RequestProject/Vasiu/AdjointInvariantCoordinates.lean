import RequestProject.Vasiu.AdjointComplexPointDeckFibres

/-! Explicit invariant/anti-invariant coordinates for the actual cover ring.
Every original element is uniquely u+v*C with u,v in the actual equalizer. -/
noncomputable section
namespace VasiuICM.StandardModularAdjointGenericObject
open StandardModularFineLevelThreeScheme StandardModularDeckInvolution
local instance nativeCoordinateAffineSelfModule : Module AffineRing AffineRing := Semiring.toModule
local instance nativeCoordinateAffineSelfDistribMulAction : DistribMulAction AffineRing AffineRing :=
  nativeCoordinateAffineSelfModule.toDistribMulAction

def invariantHalf : CoordinateRing := algebraMap ℚ CoordinateRing ((2 : ℚ)⁻¹)

theorem two_mul_invariantHalf : (2 : CoordinateRing) * invariantHalf = 1 := by
  have h := congrArg (algebraMap ℚ CoordinateRing)
    (by norm_num : (2 : ℚ) * (2 : ℚ)⁻¹ = 1)
  simpa only [map_mul,map_ofNat,map_one,invariantHalf] using! h

theorem sigma_invariantHalf : sigmaRingHom invariantHalf = invariantHalf := sigmaAlg.commutes _

def invariantCoordinate (x : CoordinateRing) : adjointSubalgebra :=
  ⟨invariantHalf * (x + sigmaRingHom x), by
    rw [mem_adjointSubalgebra_iff,map_mul,sigma_invariantHalf,map_add,sigmaRingHom_sigmaRingHom]
    ring⟩

def antiInvariantCoordinate (x : CoordinateRing) : adjointSubalgebra :=
  ⟨invariantHalf * (x - sigmaRingHom x) * cInv, by
    rw [mem_adjointSubalgebra_iff,map_mul,map_mul,sigma_invariantHalf,map_sub,
      sigmaRingHom_sigmaRingHom,sigmaRingHom_cInv]
    ring⟩

def invariantCSquare : adjointSubalgebra := ⟨c^2,c_sq_mem_adjointSubalgebra⟩

theorem invariant_coordinates_reconstruct (x : CoordinateRing) :
    (invariantCoordinate x : CoordinateRing) + (antiInvariantCoordinate x : CoordinateRing)*c = x := by
  change invariantHalf*(x+sigmaRingHom x) + (invariantHalf*(x-sigmaRingHom x)*cInv)*c = x
  have hi : cInv*c=1 := (mul_comm _ _).trans c_mul_cInv
  calc
    _ = invariantHalf*(x+sigmaRingHom x) + invariantHalf*(x-sigmaRingHom x)*(cInv*c) := by ring
    _ = (2*invariantHalf)*x := by rw [hi]; ring
    _ = x := by rw [two_mul_invariantHalf,one_mul]

theorem invariant_coordinates_unique (a b a' b' : adjointSubalgebra)
    (h : (a : CoordinateRing)+(b : CoordinateRing)*c = (a' : CoordinateRing)+(b' : CoordinateRing)*c) :
    a = a' ∧ b = b' := by
  have hs := congrArg sigmaRingHom h
  simp only [map_add,map_mul,sigmaRingHom_c,
    (mem_adjointSubalgebra_iff _).mp a.property,
    (mem_adjointSubalgebra_iff _).mp b.property,
    (mem_adjointSubalgebra_iff _).mp a'.property,
    (mem_adjointSubalgebra_iff _).mp b'.property] at hs
  have hb : (2 : CoordinateRing)*((b : CoordinateRing)-(b' : CoordinateRing))*c=0 := by
    linear_combination h-hs
  have hb' : (b : CoordinateRing)=(b' : CoordinateRing) := by
    apply sub_eq_zero.mp
    exact two_isUnit.mul_right_eq_zero.mp (c_isUnit.mul_left_eq_zero.mp hb)
  have ha' : (a : CoordinateRing)=(a' : CoordinateRing) := by
    rw [hb'] at h
    exact add_right_cancel h
  exact ⟨Subtype.ext ha',Subtype.ext hb'⟩

end VasiuICM.StandardModularAdjointGenericObject
#print axioms VasiuICM.StandardModularAdjointGenericObject.invariant_coordinates_reconstruct
#print axioms VasiuICM.StandardModularAdjointGenericObject.invariant_coordinates_unique
#print axioms VasiuICM.StandardModularAdjointGenericObject.invariantCoordinate
#print axioms VasiuICM.StandardModularAdjointGenericObject.antiInvariantCoordinate
