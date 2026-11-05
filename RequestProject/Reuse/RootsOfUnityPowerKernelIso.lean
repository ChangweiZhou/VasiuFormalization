import RequestProject.Reuse.RootsOfUnityPowerGroupMorphism
import RequestProject.Reuse.RootsOfUnityIntrinsicTorsionIso
import RequestProject.Reuse.CommGroupSchemeKernel

/-! The actual pullback kernel of the roots-of-unity power morphism. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM
open CommGroupSchemeOver
variable (R : Type u) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]

/-- The literal inclusion of mth roots is killed by the actual power morphism. -/
theorem rootsUnityKernelInclusion_comp_power :
    rootsUnityInclusionOver R (Nat.dvd_mul_right m n) ≫ rootsUnityPowerMapOver R m n = 1 := by
  letI := rootsUnityGrpObj R n
  let Y := (rootsUnityCommGroupScheme R m).overObj
  apply (rootsUnitySchemePointEquiv R n Y).injective
  apply rootsOfUnity.coe_injective
  dsimp only
  rw [rootsUnityPowerMap_point_value, rootsUnitySchemePointEquiv_one]
  have hi := rootsUnityInclusion_point_value R (Nat.dvd_mul_right m n) Y (𝟙 Y)
  rw [Category.id_comp] at hi
  change (rootsUnitySchemePointEquiv R (m * n) Y
      (rootsUnityInclusionOver R (Nat.dvd_mul_right m n))).val.val ^ m = 1
  rw [hi]
  exact (mem_rootsOfUnity' m (rootsUnitySchemePointEquiv R m Y (𝟙 Y)).val).mp
    (rootsUnitySchemePointEquiv R m Y (𝟙 Y)).property

/-- Every power-killed point lifts uniquely through that same literal inclusion. -/
theorem rootsUnityPowerKernel_existsUnique_lift
    (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R (m * n)).overObj)
    (ha : a ≫ rootsUnityPowerMapOver R m n = 1) :
    ∃! b : Y ⟶ (rootsUnityCommGroupScheme R m).overObj,
      b ≫ rootsUnityInclusionOver R (Nat.dvd_mul_right m n) = a := by
  letI := rootsUnityInclusionOver_isMonHom R (Nat.dvd_mul_left n m)
  have hm : a ≫ (rootsUnityCommGroupScheme R (m * n)).mulByNOver m = 1 := by
    rw [← rootsUnityPowerMapOver_comp_inclusion R m n, ← Category.assoc, ha, MonObj.one_comp]
  exact rootsUnityInclusion_existsUnique_lift R (Nat.dvd_mul_right m n) Y a hm

/-- The actual scheme kernel, with its original represented group structure, is mu_m. -/
theorem rootsUnity_exists_powerKernelIso :
    let G := rootsUnityCommGroupScheme R (m * n)
    let H := rootsUnityCommGroupScheme R n
    let f := rootsUnityPowerMapOver R m n
    letI := rootsUnityPowerMapOver_isMonHom R m n
    let K := morphismKernel G H f
    let i : K.overObj ⟶ G.overObj := Over.homMk (morphismKernelIncl G H f)
      (morphismKernelIncl_comp_hom G H f)
    ∃ e : (rootsUnityCommGroupScheme R m).overObj ≅ K.overObj,
      e.hom ≫ i = rootsUnityInclusionOver R (Nat.dvd_mul_right m n) ∧
      e.inv ≫ rootsUnityInclusionOver R (Nat.dvd_mul_right m n) = i ∧
      IsMonHom e.hom ∧ IsMonHom e.inv := by
  dsimp only
  let G := rootsUnityCommGroupScheme R (m * n)
  let H := rootsUnityCommGroupScheme R n
  let M := rootsUnityCommGroupScheme R m
  let f := rootsUnityPowerMapOver R m n
  letI : IsMonHom f := rootsUnityPowerMapOver_isMonHom R m n
  let K := morphismKernel G H f
  let i : K.overObj ⟶ G.overObj := Over.homMk (morphismKernelIncl G H f)
    (morphismKernelIncl_comp_hom G H f)
  let j := rootsUnityInclusionOver R (Nat.dvd_mul_right m n)
  haveI : IsMonHom i := morphismKernelIncl_isMonHom G H f
  haveI : IsMonHom j := rootsUnityInclusionOver_isMonHom R (Nat.dvd_mul_right m n)
  haveI : Mono i.left := by
    change Mono (pullback.fst f.left H.one)
    infer_instance
  haveI : Mono i := Over.mono_of_mono_left _
  haveI : IsClosedImmersion (rootsUnityInclusion R (Nat.dvd_mul_right m n)) :=
    rootsUnityInclusion_isClosedImmersion R (Nat.dvd_mul_right m n)
  haveI : Mono j.left := by
    change Mono (rootsUnityInclusion R (Nat.dvd_mul_right m n))
    infer_instance
  haveI : Mono j := Over.mono_of_mono_left _
  have hj : j ≫ f = 1 := rootsUnityKernelInclusion_comp_power R m n
  let a : M.overObj ⟶ K.overObj :=
    (morphismKernelRepresentableBy G H f).homEquiv.symm ⟨j, hj⟩
  have ha : a ≫ i = j := congrArg Subtype.val
    ((morphismKernelRepresentableBy G H f).homEquiv.apply_symm_apply ⟨j, hj⟩)
  have hi : i ≫ f = 1 := by
    apply Over.OverMorphism.ext
    exact morphismKernelIncl_comp_map G H f
  obtain ⟨b, hb, _⟩ := rootsUnityPowerKernel_existsUnique_lift R m n K.overObj i hi
  have hab : a ≫ b = 𝟙 M.overObj := by
    apply (cancel_mono j).1
    rw [Category.assoc, hb, ha, Category.id_comp]
  have hba : b ≫ a = 𝟙 K.overObj := by
    apply (cancel_mono i).1
    rw [Category.assoc, ha, hb, Category.id_comp]
  let e : M.overObj ≅ K.overObj := ⟨a, b, hab, hba⟩
  have he : e.hom ≫ i = j := ha
  have hei : e.inv ≫ j = i := hb
  haveI : IsMonHom e.hom := by
    apply isMonHom_of_pointwise
    · intro Y
      apply (cancel_mono i).1
      simp only [Category.assoc, he, MonObj.one_comp]
    · intro Y a b
      apply (cancel_mono i).1
      simp only [Category.assoc, he, MonObj.mul_comp]
  haveI : IsMonHom e.inv := by
    apply isMonHom_of_pointwise
    · intro Y
      apply (cancel_mono j).1
      simp only [Category.assoc, hei, MonObj.one_comp]
    · intro Y a b
      apply (cancel_mono j).1
      simp only [Category.assoc, hei, MonObj.mul_comp]
  exact ⟨e, he, hei, inferInstance, inferInstance⟩
end VasiuICM
