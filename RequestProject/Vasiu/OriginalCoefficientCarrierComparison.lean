import RequestProject.Vasiu.FiniteCoefficientBaseChangeLimit
import RequestProject.Crystalline.AbelianSchemeCore

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The canonical original carrier comparison at each actual coefficient
stage, with BOTH legs. Its first leg is the exact map used in all operation
readbacks; no arbitrary existential comparison is treated as equivariant. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  (A : AbelianSchemeCore (Spec (.of R)))
  {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
  (k : (FiniteCoefficientIndex D R)ᵒᵖ)

def coefficientCarrierComparison :
    pullback (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))
      ((finiteCoefficientSpecCone D R).π.app k) ≅ A.carrier :=
  (finiteCoefficientBaseChangeProjection_isPullback p0 k).isoPullback.symm ≪≫ e

@[reassoc]
theorem coefficientCarrierComparison_inv_fst :
    (A.coefficientCarrierComparison p0 e k).inv ≫ pullback.fst _ _ =
      e.inv ≫ finiteCoefficientBaseChangeProjection p0 k := by
  simp only [coefficientCarrierComparison,Iso.trans_inv,Iso.symm_inv,
    Category.assoc,IsPullback.isoPullback_hom_fst]

@[reassoc]
theorem coefficientCarrierComparison_inv_snd
    (he : e.inv ≫ pullback.snd _ _ = A.hom) :
    (A.coefficientCarrierComparison p0 e k).inv ≫ pullback.snd _ _ = A.hom := by
  simp only [coefficientCarrierComparison,Iso.trans_inv,Iso.symm_inv,
    Category.assoc,IsPullback.isoPullback_hom_snd]
  exact he

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.coefficientCarrierComparison_inv_fst
#print axioms VasiuICM.AbelianSchemeCore.coefficientCarrierComparison_inv_snd
