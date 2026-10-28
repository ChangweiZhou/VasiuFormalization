import RequestProject.Vasiu.QuasiCompactStructureSheafFlatH0BaseChange
import RequestProject.Vasiu.StructureModulePullbackRingReadback

/-! The produced flat comparison for actual structure-sheaf sections sends
a pure tensor d ⊗ s to q*(d) f*(s), with both original pullback projections.
No nonflat fibre or formal-completion comparison is asserted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
namespace VasiuICM.ActualCech
open Scheme.Modules
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]

theorem structureModule_flat_H0_baseChange_ringReadback
    (p : X ⟶ S) [QuasiCompact p] [IsSeparated p] (g : T ⟶ S) :
    let f := pullback.fst p g
    let q := pullback.snd p g
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Module.Flat Γ(S,⊤) Γ(T,⊤) →
      ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)]
          baseSections p (SheafOfModules.unit X.ringCatSheaf) ⊤
          ≃ₗ[Γ(T,⊤)] baseSections q
            (SheafOfModules.unit (pullback p g).ringCatSheaf) ⊤,
        ∀ (d : Γ(T,⊤)) (s : baseSections p (SheafOfModules.unit X.ringCatSheaf) ⊤),
          E (d ⊗ₜ[Γ(S,⊤)] s) = q.appTop.hom d * f.appTop.hom s := by
  classical
  dsimp only
  let f := pullback.fst p g
  let q := pullback.snd p g
  let M := SheafOfModules.unit X.ringCatSheaf
  let P := (Scheme.Modules.pullback f).obj M
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  intro hflat
  obtain ⟨ι,hι,U,hcov,haff⟩ := exists_qc_separated_affine_cover p
  letI : Fintype ι := hι
  obtain ⟨H,hH⟩ := exists_finite_framed_flat_H0_baseChange p g M U hcov
    (fun i => unitSection (U i).1) (fun i => isFrameOn_unitSection (U i).1) haff hflat
  let Oi := fun i : ι => f ⁻¹ᵁ (U i).1
  have hcoverT : iSup Oi = ⊤ := f.iSup_preimage_eq_top hcov
  have hglobal (d : D) (s : baseSections p M ⊤) :
      H (d ⊗ₜ[R] s) = (q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp)).hom d •
        pullbackLocalSection f (s : Γ(M,⊤)) := by
    let F : TopCat.Sheaf Ab (pullback p g : Scheme.{u}) := ⟨P.presheaf,P.isSheaf⟩
    apply F.eq_of_locally_eq' Oi ⊤ (fun i => homOfLE le_top) (by rw [hcoverT])
    intro i
    rw [hH d s i, Scheme.Modules.map_smul]
    have hq : (pullback p g).presheaf.map (homOfLE (show Oi i ≤ ⊤ from le_top)).op
        ((q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp)).hom d) =
        (q.appLE ⊤ (Oi i) (by simp)).hom d :=
      ConcreteCategory.congr_hom (q.appLE_map (by simp)
        (homOfLE (show Oi i ≤ ⊤ from le_top)).op) d
    rw [hq]
    congr 1
    exact (map_homOfLE_pullbackLocalSection f
      (show (U i).1 ≤ ⊤ from le_top) (s : Γ(M,⊤))).symm
  let E := H.trans (moduleIsoBaseSectionsEquiv q (pullbackUnitIso f) ⊤)
  refine ⟨E,?_⟩
  intro d s
  change (pullbackUnitIso f).hom.app ⊤ (H (d ⊗ₜ[R] s)) = _
  rw [hglobal]
  have hqtop : q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp) = q.appTop := q.appLE_eq_app
  rw [hqtop,Hom.app_smul]
  have hr := pullbackUnitIso_hom_app_pullbackLocalSection f ⊤ (s : Γ(X,⊤))
  change (pullbackUnitIso f).hom.app ⊤ (pullbackLocalSection f s) = f.appTop.hom s at hr
  exact congrArg (fun z : Γ(pullback p g,⊤) => q.appTop.hom d * z) hr

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.structureModule_flat_H0_baseChange_ringReadback
