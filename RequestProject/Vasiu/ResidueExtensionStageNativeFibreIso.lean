import Mathlib.AlgebraicGeometry.Fiber
import RequestProject.Vasiu.NativeClosedPointResidueIso
import RequestProject.Vasiu.ResidueExtensionFieldMap
import RequestProject.Vasiu.PointedIteratedPullbackComparison

/-! The actual residue-extension stage's native closed fibre is canonically
isomorphic to the original family over the GIVEN field L, with all coefficient
maps fixed by the checked residue equivalence readback. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {B : Type u} [CommRing B] [IsLocalRing B]
variable {L : Type u} [Field L] [Algebra B L]
  [Algebra (IsLocalRing.ResidueField B) L]
  [IsScalarTower B (IsLocalRing.ResidueField B) L]
variable {n : ℕ} (f : MvPolynomial (Fin n) B →ₐ[B] L) (hf : Function.Surjective f)
local instance residueStage_nativeFibre_kernel_prime :
    (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime f.toRingHom

def residueExtensionStage_toField : residueExtensionStage f →+* L :=
  (residueExtensionStage_residueEquiv f hf).toRingHom.comp
    (IsLocalRing.residue (residueExtensionStage f))

theorem residueExtensionStage_toField_scalar (b : B) :
    residueExtensionStage_toField f hf (algebraMap B (residueExtensionStage f) b) =
      algebraMap B L b := residueExtensionStage_residueEquiv_scalar f hf b

def residueExtensionStage_nativeResidueIso :
    (Spec (.of (residueExtensionStage f))).residueField
      (IsLocalRing.closedPoint (residueExtensionStage f)) ≅ CommRingCat.of L :=
  nativeClosedPointResidueIso (residueExtensionStage f) ≪≫
    (residueExtensionStage_residueEquiv f hf).toCommRingCatIso

theorem residueExtensionStage_nativeResidueIso_spec :
    Spec.map (residueExtensionStage_nativeResidueIso f hf).hom ≫
      (Spec (.of (residueExtensionStage f))).fromSpecResidueField
        (IsLocalRing.closedPoint (residueExtensionStage f)) =
      Spec.map (CommRingCat.ofHom (residueExtensionStage_toField f hf)) := by
  simp only [residueExtensionStage_nativeResidueIso,Iso.trans_hom,Spec.map_comp,
    Category.assoc,nativeClosedPointResidueIso_spec]
  rw [← Spec.map_comp]
  rfl

theorem residueExtensionStage_toField_spec_structure :
    Spec.map (CommRingCat.ofHom (residueExtensionStage_toField f hf)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (residueExtensionStage f))) =
        Spec.map (CommRingCat.ofHom (algebraMap B L)) := by
  rw [← Spec.map_comp]
  apply congrArg (fun h : B →+* L => Spec.map (CommRingCat.ofHom h))
  ext b
  exact residueExtensionStage_toField_scalar f hf b

def residueExtensionStage_nativeClosedFibreIso
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B)) :
    (pullback.snd p (Spec.map (CommRingCat.ofHom
      (algebraMap B (residueExtensionStage f))))).fiber
        (IsLocalRing.closedPoint (residueExtensionStage f)) ≅
      pullback p (Spec.map (CommRingCat.ofHom (algebraMap B L))) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap B (residueExtensionStage f)))
  let q := pullback.snd p g
  let r := Spec.map (CommRingCat.ofHom (residueExtensionStage_toField f hf))
  let a := (Spec (.of (residueExtensionStage f))).fromSpecResidueField
    (IsLocalRing.closedPoint (residueExtensionStage f))
  let z := Spec.map (residueExtensionStage_nativeResidueIso f hf).hom
  have hz : z ≫ a = r := residueExtensionStage_nativeResidueIso_spec f hf
  let E : pullback q r ≅ pullback q a := asIso
    (pullback.map q r q a (𝟙 _) z (𝟙 _) (by simp) (by simpa using! hz.symm))
  exact E.symm ≪≫ iteratedPullbackComparison p g r
    (Spec.map (CommRingCat.ofHom (algebraMap B L)))
      (residueExtensionStage_toField_spec_structure f hf)
end VasiuICM
#print axioms VasiuICM.residueExtensionStage_toField_scalar
#print axioms VasiuICM.residueExtensionStage_nativeResidueIso_spec
#print axioms VasiuICM.residueExtensionStage_toField_spec_structure
#print axioms VasiuICM.residueExtensionStage_nativeClosedFibreIso
