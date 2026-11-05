import RequestProject.Reuse.RootsOfUnityPowerKernelIso
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry VasiuICM VasiuICM.CommGroupSchemeOver
open scoped CategoryTheory.MonObj
variable (R : Type uConsumer) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]
example : rootsUnityInclusionOver R (Nat.dvd_mul_right m n) ≫ rootsUnityPowerMapOver R m n = 1 :=
  rootsUnityKernelInclusion_comp_power R m n
example (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R (m*n)).overObj)
    (ha : a ≫ rootsUnityPowerMapOver R m n = 1) :
    ∃! b : Y ⟶ (rootsUnityCommGroupScheme R m).overObj,
      b ≫ rootsUnityInclusionOver R (Nat.dvd_mul_right m n) = a :=
  rootsUnityPowerKernel_existsUnique_lift R m n Y a ha
example :
    let G := rootsUnityCommGroupScheme R (m*n)
    let H := rootsUnityCommGroupScheme R n
    let f := rootsUnityPowerMapOver R m n
    letI := rootsUnityPowerMapOver_isMonHom R m n
    let K := morphismKernel G H f
    let i : K.overObj ⟶ G.overObj := Over.homMk (morphismKernelIncl G H f)
      (morphismKernelIncl_comp_hom G H f)
    ∃ e : (rootsUnityCommGroupScheme R m).overObj ≅ K.overObj,
      e.hom ≫ i = rootsUnityInclusionOver R (Nat.dvd_mul_right m n) ∧
      e.inv ≫ rootsUnityInclusionOver R (Nat.dvd_mul_right m n) = i ∧
      IsMonHom e.hom ∧ IsMonHom e.inv := rootsUnity_exists_powerKernelIso R m n
