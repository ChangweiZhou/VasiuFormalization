import RequestProject.Reuse.RootsOfUnityPowerMapFaithfullyFlat
import RequestProject.Reuse.RootsOfUnityDivisibilityInclusion
import RequestProject.Reuse.RootsOfUnityIntrinsicMultiplication

/-! The literal roots-of-unity power map as a morphism of the represented groups. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R] (m n : ℕ)

/-- The literal power map is over the original base ring. -/
theorem rootsUnityPowerMap_over :
    rootsUnityPowerMap R m n ≫ rootsUnityStructure R n = rootsUnityStructure R (m * n) := by
  change Spec.map (CommRingCat.ofHom (rootsUnityPowerAlgHom R m n).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R n))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R (m * n))))
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact (rootsUnityPowerAlgHom R m n).commutes r

variable [NeZero m] [NeZero n]

/-- The same scheme morphism, viewed over Spec R. -/
def rootsUnityPowerMapOver :
    (rootsUnityCommGroupScheme R (m * n)).overObj ⟶ (rootsUnityCommGroupScheme R n).overObj :=
  Over.homMk (rootsUnityPowerMap R m n) (rootsUnityPowerMap_over R m n)

/-- On every test scheme the represented global unit is raised to its mth power. -/
theorem rootsUnityPowerMap_point_value (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R (m * n)).overObj) :
    (rootsUnitySchemePointEquiv R n Y (a ≫ rootsUnityPowerMapOver R m n)).val.val =
      (rootsUnitySchemePointEquiv R (m * n) Y a).val.val ^ m := by
  change (affinePointRingEquiv Y.left (CommRingCat.of (rootsUnityAlgebra R n))
    (a.left ≫ Spec.map (CommRingCat.ofHom (rootsUnityPowerAlgHom R m n).toRingHom))).hom
      (AdjoinRoot.root ((X : R[X]) ^ n - 1)) =
    (affinePointRingEquiv Y.left (CommRingCat.of (rootsUnityAlgebra R (m * n))) a.left).hom
      (AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1)) ^ m
  rw [affinePointRingEquiv_postcomp]
  change (affinePointRingEquiv Y.left (CommRingCat.of (rootsUnityAlgebra R (m * n))) a.left).hom
    (rootsUnityPowerAlgHom R m n (AdjoinRoot.root ((X : R[X]) ^ n - 1))) = _
  rw [rootsUnityPowerAlgHom_root, map_pow]

/-- The pointwise power law proves preservation of the actual group operations. -/
theorem rootsUnityPowerMapOver_isMonHom : IsMonHom (rootsUnityPowerMapOver R m n) := by
  letI := rootsUnityGrpObj R (m * n)
  letI := rootsUnityGrpObj R n
  apply isMonHom_of_pointwise
  · intro Y
    apply (rootsUnitySchemePointEquiv R n Y).injective
    apply rootsOfUnity.coe_injective
    dsimp only
    rw [rootsUnityPowerMap_point_value, rootsUnitySchemePointEquiv_one,
      rootsUnitySchemePointEquiv_one]
    exact one_pow m
  · intro Y a b
    apply (rootsUnitySchemePointEquiv R n Y).injective
    apply rootsOfUnity.coe_injective
    dsimp only
    rw [rootsUnityPowerMap_point_value, rootsUnitySchemePointEquiv_mul,
      rootsUnitySchemePointEquiv_mul]
    change ((rootsUnitySchemePointEquiv R (m * n) Y a).val.val *
        (rootsUnitySchemePointEquiv R (m * n) Y b).val.val) ^ m =
      (rootsUnitySchemePointEquiv R n Y (a ≫ rootsUnityPowerMapOver R m n)).val.val *
        (rootsUnitySchemePointEquiv R n Y (b ≫ rootsUnityPowerMapOver R m n)).val.val
    rw [rootsUnityPowerMap_point_value, rootsUnityPowerMap_point_value, mul_pow]

/-- Inclusion after the power map is the actual intrinsic multiplier on the larger group. -/
theorem rootsUnityPowerMapOver_comp_inclusion :
    rootsUnityPowerMapOver R m n ≫ rootsUnityInclusionOver R (Nat.dvd_mul_left n m) =
      (rootsUnityCommGroupScheme R (m * n)).mulByNOver m := by
  let G := rootsUnityCommGroupScheme R (m * n)
  apply (rootsUnitySchemePointEquiv R (m * n) G.overObj).injective
  apply rootsOfUnity.coe_injective
  dsimp only
  rw [rootsUnityInclusion_point_value]
  have hp := rootsUnityPowerMap_point_value R m n G.overObj (𝟙 G.overObj)
  rw [Category.id_comp] at hp
  rw [hp]
  have hm := rootsUnity_mulByN_point R (m * n) m G.overObj (𝟙 G.overObj)
  rw [Category.id_comp] at hm
  rw [hm]
  rfl

/-- Power after inclusion is the actual intrinsic multiplier on the smaller group. -/
theorem rootsUnityInclusion_comp_powerMapOver :
    rootsUnityInclusionOver R (Nat.dvd_mul_left n m) ≫ rootsUnityPowerMapOver R m n =
      (rootsUnityCommGroupScheme R n).mulByNOver m := by
  let G := rootsUnityCommGroupScheme R n
  apply (rootsUnitySchemePointEquiv R n G.overObj).injective
  apply rootsOfUnity.coe_injective
  dsimp only
  rw [rootsUnityPowerMap_point_value]
  have hi := rootsUnityInclusion_point_value R (Nat.dvd_mul_left n m) G.overObj (𝟙 G.overObj)
  rw [Category.id_comp] at hi
  rw [hi]
  have hm := rootsUnity_mulByN_point R n m G.overObj (𝟙 G.overObj)
  rw [Category.id_comp] at hm
  rw [hm]
  rfl
end VasiuICM
