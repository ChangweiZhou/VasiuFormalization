import RequestProject.Vasiu.NativeGeometricallyConnectedSourceDescent
import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionFiniteEtale
import RequestProject.Vasiu.WeierstrassCubicGeometricFibres

/-! Every geometric fibre of the SAME actual glued cyclic quotient is
connected: the original cubic fibre maps onto it by the produced universally
surjective quotient. No properness or smoothness of the target is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicGluedQuotientStructure_geometricallyConnected :
    geometrically (fun T : Scheme => ConnectedSpace T)
      (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
  letI : Surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
    (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).2.2
  apply nativeGeometricallyConnected_of_surjective_comp
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
  rw [nativeCyclicGluedQuotientProjection_over]
  exact structureMorphism_geometricallyConnected W

#print axioms nativeCyclicGluedQuotientStructure_geometricallyConnected
end VasiuICM.WeierstrassCubic
