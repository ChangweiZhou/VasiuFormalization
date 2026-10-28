import RequestProject.Vasiu.FiniteFramedFlatH0BaseChange
import RequestProject.Vasiu.OpenPullbackImageLinear
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Localization.BaseChange

/-! Actual basic-open localization from the
produced flat H0 comparison, not from an assumed localization/QC property. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
namespace VasiuICM.ActualCech
open Scheme.Modules
variable {X S : Scheme.{u}} [IsAffine S] {ι : Type v} [Fintype ι]

theorem finite_framed_basicOpen_isLocalizedModule
    (p : X ⟶ S) (M : X.Modules)
    (U : ι → X.affineOpens) (hcover : (⨆ i, (U i).1) = ⊤)
    (η : ∀ i, Γ(M,(U i).1)) (hη : ∀ i, IsFrameOn (η i) (U i).1)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1))
    (r : Γ(S,⊤)) :
    IsLocalizedModule (.powers r)
      (restrict p M (show p ⁻¹ᵁ S.basicOpen r ≤ ⊤ from le_top)) := by
  classical
  let V := S.basicOpen r
  let g := V.ι
  let f := pullback.fst p g
  let q := pullback.snd p g
  let P := (Scheme.Modules.pullback f).obj M
  let R := Γ(S,⊤)
  let D := Γ(V,⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  letI : IsLocalization.Away r D := basicOpen_appLE_isLocalization r
  have hflat : Module.Flat R D :=
    g.flat_appLE (isAffineOpen_top S) (isAffineOpen_top V.toScheme) (by simp)
  obtain ⟨H,hH⟩ := exists_finite_framed_flat_H0_baseChange
    p g M U hcover η hη haff hflat
  let Oi := fun i => f ⁻¹ᵁ (U i).1
  have hcoverT : iSup Oi = ⊤ := f.iSup_preimage_eq_top hcover
  have hglobal (d : D) (s : baseSections p M ⊤) :
      H (d ⊗ₜ[R] s) = (q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp)).hom d •
        pullbackLocalSection f (s : Γ(M,⊤)) := by
    let F : TopCat.Sheaf Ab (pullback p g : Scheme) := ⟨P.presheaf,P.isSheaf⟩
    apply F.eq_of_locally_eq' Oi ⊤ (fun i => homOfLE le_top) (by rw [hcoverT])
    intro i
    rw [hH d s i, Scheme.Modules.map_smul]
    have hq : (pullback p g).presheaf.map
        (homOfLE (show Oi i ≤ ⊤ from le_top)).op
        ((q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp)).hom d) =
        (q.appLE ⊤ (Oi i) (by simp)).hom d :=
      ConcreteCategory.congr_hom (q.appLE_map (by simp)
        (homOfLE (show Oi i ≤ ⊤ from le_top)).op) d
    rw [hq]
    congr 1
    exact (map_homOfLE_pullbackLocalSection f
      (show (U i).1 ≤ ⊤ from le_top) (s : Γ(M,⊤))).symm
  letI : Module D (openPullbackImageSections p M V) :=
    openPullbackImageModule p M V
  letI : IsScalarTower R D (openPullbackImageSections p M V) :=
    openPullbackImageScalarTower p M V
  let E : D ⊗[R] baseSections p M ⊤ ≃ₗ[D] openPullbackImageSections p M V :=
    H.trans (openPullbackImageLinearEquiv p M V)
  have himage : IsLocalizedModule (.powers r)
      (restrict p M (show f ''ᵁ ⊤ ≤ ⊤ from le_top)) := by
    apply (isLocalizedModule_iff_isBaseChange (.powers r) D _).mpr
    refine IsBaseChange.of_equiv E ?_
    intro s
    change openPullbackImageLinearEquiv p M V (H (1 ⊗ₜ[R] s)) = _
    rw [hglobal, map_one, one_smul]
    exact openPullbackImageLinearEquiv_pullbackLocalSection p M V (s : Γ(M,⊤))
  change IsLocalizedModule (.powers r)
    (restrict p M (show p ⁻¹ᵁ V ≤ ⊤ from le_top))
  rw [← openPullback_image_top p V]
  exact himage

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.finite_framed_basicOpen_isLocalizedModule
