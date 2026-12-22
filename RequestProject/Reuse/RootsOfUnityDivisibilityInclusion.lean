import RequestProject.Reuse.RootsOfUnityGroupScheme
import RequestProject.Crystalline.KernelGroupObject
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Literal coordinate inclusions of roots-of-unity group schemes under divisibility. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R] {m n : ℕ} (hmn : m ∣ n)

/-- The target generator is sent to the unchanged source generator. -/
def rootsUnityInclusionAlgHom : rootsUnityAlgebra R n →ₐ[R] rootsUnityAlgebra R m :=
  AdjoinRoot.liftAlgHom ((X : R[X]) ^ n - 1) (Algebra.ofId R (rootsUnityAlgebra R m))
    (AdjoinRoot.root ((X : R[X]) ^ m - 1)) (by
      have hp : AdjoinRoot.root ((X : R[X]) ^ m - 1) ^ n = 1 := by
        obtain ⟨d, rfl⟩ := hmn
        rw [pow_mul, rootsUnityAlgebra_root_pow, one_pow]
      simpa using! sub_eq_zero.mpr hp)

@[simp] theorem rootsUnityInclusionAlgHom_root :
    rootsUnityInclusionAlgHom R hmn (AdjoinRoot.root ((X : R[X]) ^ n - 1)) =
      AdjoinRoot.root ((X : R[X]) ^ m - 1) := AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Coordinate surjectivity follows from the literal polynomial generators. -/
theorem rootsUnityInclusionAlgHom_surjective : Function.Surjective (rootsUnityInclusionAlgHom R hmn) := by
  intro y
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective (g := (X : R[X]) ^ m - 1) y
  refine ⟨AdjoinRoot.mk ((X : R[X]) ^ n - 1) q, ?_⟩
  change aeval (AdjoinRoot.root ((X : R[X]) ^ m - 1)) q = AdjoinRoot.mk ((X : R[X]) ^ m - 1) q
  exact AdjoinRoot.aeval_eq q

/-- The actual affine scheme map, not a separately chosen inclusion. -/
def rootsUnityInclusion :
    Spec (CommRingCat.of (rootsUnityAlgebra R m)) ⟶ Spec (CommRingCat.of (rootsUnityAlgebra R n)) :=
  Spec.map (CommRingCat.ofHom (rootsUnityInclusionAlgHom R hmn).toRingHom)

theorem rootsUnityInclusion_over :
    rootsUnityInclusion R hmn ≫ rootsUnityStructure R n = rootsUnityStructure R m := by
  change Spec.map (CommRingCat.ofHom (rootsUnityInclusionAlgHom R hmn).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R n))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R m)))
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact (rootsUnityInclusionAlgHom R hmn).commutes r

theorem rootsUnityInclusion_isClosedImmersion : IsClosedImmersion (rootsUnityInclusion R hmn) :=
  IsClosedImmersion.spec_of_surjective _ (rootsUnityInclusionAlgHom_surjective R hmn)

variable [NeZero m] [NeZero n]

def rootsUnityInclusionOver :
    (rootsUnityCommGroupScheme R m).overObj ⟶ (rootsUnityCommGroupScheme R n).overObj :=
  Over.homMk (rootsUnityInclusion R hmn) (rootsUnityInclusion_over R hmn)

/-- Every point retains its literal root-valued global section. -/
theorem rootsUnityInclusion_point_value (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R m).overObj) :
    (rootsUnitySchemePointEquiv R n Y (a ≫ rootsUnityInclusionOver R hmn)).val.val =
      (rootsUnitySchemePointEquiv R m Y a).val.val := by
  change (affinePointRingEquiv Y.left (CommRingCat.of (rootsUnityAlgebra R n))
    (a.left ≫ Spec.map (CommRingCat.ofHom (rootsUnityInclusionAlgHom R hmn).toRingHom))).hom
      (AdjoinRoot.root ((X : R[X]) ^ n - 1)) =
    (affinePointRingEquiv Y.left (CommRingCat.of (rootsUnityAlgebra R m)) a.left).hom
      (AdjoinRoot.root ((X : R[X]) ^ m - 1))
  rw [affinePointRingEquiv_postcomp]
  change (affinePointRingEquiv Y.left (CommRingCat.of (rootsUnityAlgebra R m)) a.left).hom
    (rootsUnityInclusionAlgHom R hmn (AdjoinRoot.root ((X : R[X]) ^ n - 1))) = _
  rw [rootsUnityInclusionAlgHom_root]

/-- The actual scheme inclusion preserves the represented group operations. -/
theorem rootsUnityInclusionOver_isMonHom : IsMonHom (rootsUnityInclusionOver R hmn) := by
  letI := rootsUnityGrpObj R m
  letI := rootsUnityGrpObj R n
  apply isMonHom_of_pointwise
  · intro Y
    apply (rootsUnitySchemePointEquiv R n Y).injective
    apply rootsOfUnity.coe_injective
    dsimp only
    rw [rootsUnityInclusion_point_value]
    simp only [rootsUnitySchemePointEquiv_one]
    rfl
  · intro Y a b
    apply (rootsUnitySchemePointEquiv R n Y).injective
    apply rootsOfUnity.coe_injective
    dsimp only
    rw [rootsUnityInclusion_point_value, rootsUnitySchemePointEquiv_mul,
      rootsUnitySchemePointEquiv_mul]
    change (rootsUnitySchemePointEquiv R m Y a).val.val *
        (rootsUnitySchemePointEquiv R m Y b).val.val =
      (rootsUnitySchemePointEquiv R n Y (a ≫ rootsUnityInclusionOver R hmn)).val.val *
        (rootsUnitySchemePointEquiv R n Y (b ≫ rootsUnityInclusionOver R hmn)).val.val
    rw [rootsUnityInclusion_point_value, rootsUnityInclusion_point_value]
end VasiuICM
