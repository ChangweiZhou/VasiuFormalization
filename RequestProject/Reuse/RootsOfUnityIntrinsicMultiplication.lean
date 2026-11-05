import RequestProject.Reuse.RootsOfUnityGroupScheme
import RequestProject.Crystalline.TorsionHom

/-! Intrinsic multiplication on the represented roots-of-unity group scheme. -/
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM

/-- Actual multiplication by m acts on every represented point by the mth power. -/
theorem rootsUnity_mulByN_point (R : Type u) [CommRing R] (n : ℕ) [NeZero n]
    (m : ℕ) (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R n).overObj) :
    rootsUnitySchemePointEquiv R n Y
      (a ≫ (rootsUnityCommGroupScheme R n).mulByNOver m) =
        (rootsUnitySchemePointEquiv R n Y a) ^ m := by
  letI := rootsUnityGrpObj R n
  rw [CommGroupSchemeOver.mulByNOver, MonObj.comp_pow, Category.comp_id]
  exact map_pow ((yonedaGrpObjIsoOfRepresentableBy _ (rootsUnityOverFunctor R n)
    (rootsUnityRepresentableBy R n)).hom.app (op Y)).hom a m

/-- The multiplier n kills the actual group object, not its coordinate algebra. -/
theorem rootsUnity_mulByNOver_self (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    (rootsUnityCommGroupScheme R n).mulByNOver n =
      (1 : (rootsUnityCommGroupScheme R n).overObj ⟶ (rootsUnityCommGroupScheme R n).overObj) := by
  let G := rootsUnityCommGroupScheme R n
  apply (rootsUnitySchemePointEquiv R n G.overObj).injective
  have hp := rootsUnity_mulByN_point R n n G.overObj (𝟙 G.overObj)
  rw [Category.id_comp] at hp
  rw [hp]
  have hpow : (rootsUnitySchemePointEquiv R n G.overObj (𝟙 G.overObj)) ^ n = 1 := by
    apply Subtype.ext
    exact (rootsUnitySchemePointEquiv R n G.overObj (𝟙 G.overObj)).property
  rw [hpow]
  exact (rootsUnitySchemePointEquiv_one R n G.overObj).symm

/-- The literal scheme multiplication map is the zero group map. -/
theorem rootsUnity_mulByN_self (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    (rootsUnityCommGroupScheme R n).mulByN n =
      (rootsUnityCommGroupScheme R n).hom ≫ (rootsUnityCommGroupScheme R n).one := by
  have h := congrArg (fun q => q.left) (rootsUnity_mulByNOver_self R n)
  exact h
end VasiuICM
