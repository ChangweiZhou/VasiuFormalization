import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Stalk

/-! Canonical identification of the native scheme residue field at a local
closed point with the literal local-ring residue field, including its Spec map. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (C : Type u) [CommRing C] [IsLocalRing C]

def nativeClosedPointResidueIso :
    (Spec (.of C)).residueField (IsLocalRing.closedPoint C) ≅
      CommRingCat.of (IsLocalRing.ResidueField C) :=
  (IsLocalRing.ResidueField.mapEquiv
    (stalkClosedPointIso (.of C)).commRingCatIsoToRingEquiv).toCommRingCatIso

theorem nativeClosedPointResidueIso_residue :
    (Spec (.of C)).residue (IsLocalRing.closedPoint C) ≫
      (nativeClosedPointResidueIso C).hom =
    (stalkClosedPointIso (.of C)).hom ≫
      CommRingCat.ofHom (IsLocalRing.residue C) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  rfl

theorem nativeClosedPointResidueIso_spec :
    Spec.map (nativeClosedPointResidueIso C).hom ≫
      (Spec (.of C)).fromSpecResidueField (IsLocalRing.closedPoint C) =
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue C)) := by
  rw [Scheme.fromSpecResidueField,← Spec_stalkClosedPointIso,
    ← Spec.map_comp_assoc,← Spec.map_comp]
  rw [nativeClosedPointResidueIso_residue,Iso.inv_hom_id_assoc]
end VasiuICM
#print axioms VasiuICM.nativeClosedPointResidueIso
#print axioms VasiuICM.nativeClosedPointResidueIso_residue
#print axioms VasiuICM.nativeClosedPointResidueIso_spec
