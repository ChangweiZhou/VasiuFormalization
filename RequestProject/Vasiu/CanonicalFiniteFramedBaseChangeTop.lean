--  Produces the actual tensor comparison from
-- the actual finite Cech flat-cokernel theorem, then proves canonical BC bijective.
import RequestProject.Vasiu.CanonicalBaseChangeTopCriterion
import RequestProject.Vasiu.FiniteFramedH0FlatCokernel
import RequestProject.Vasiu.ActualCechPushforwardTop

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
open Scheme.Modules
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]

theorem canonicalBaseChange_top_bijective_of_finite_framed_flat_cokernel
    (p : X ⟶ S) (g : T ⟶ S) (M : X.Modules)
    {ι : Type u} [Fintype ι]
    (U : ι → X.affineOpens) (hcover : (⨆ i, (U i).1) = ⊤)
    (η : ∀ i, Γ(M,(U i).1)) (hη : ∀ i, IsFrameOn (η i) (U i).1)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1))
    [Module.Flat Γ(S,⊤) (ActualCech.C1 p M (fun i => (U i).1))]
    [Module.Flat Γ(S,⊤) (ActualCech.C1 p M (fun i => (U i).1) ⧸
      LinearMap.range (ActualCech.differential p M (fun i => (U i).1)))]
    {κ : Type u} [Fintype κ]
    (J : (Scheme.Modules.pushforward p).obj M ≅
      SheafOfModules.free (R := S.ringCatSheaf) κ) :
    Function.Bijective (Hom.app
      (pushforwardBaseChangeHom p (CategoryTheory.Limits.pullback.snd p g)
        (CategoryTheory.Limits.pullback.fst p g) g CategoryTheory.Limits.pullback.condition M) ⊤) := by
  classical
  let f := CategoryTheory.Limits.pullback.fst p g
  let q := CategoryTheory.Limits.pullback.snd p g
  let P := (Scheme.Modules.pullback f).obj M
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨H,hH⟩ := ActualCech.exists_finite_framed_H0_baseChange_of_flat_cokernel
    p g M U hcover η hη haff inferInstance inferInstance
  let Oi := fun i : ι => f ⁻¹ᵁ (U i).1
  have hcoverT : iSup Oi = ⊤ := f.iSup_preimage_eq_top hcover
  have hglobal (d : D) (s : ActualCech.baseSections p M ⊤) :
      H (d ⊗ₜ[R] s) = (q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp)).hom d •
        pullbackLocalSection f (s : Γ(M,⊤)) := by
    let F : TopCat.Sheaf Ab (CategoryTheory.Limits.pullback p g : Scheme.{u}) := ⟨P.presheaf,P.isSheaf⟩
    apply F.eq_of_locally_eq' Oi ⊤ (fun i => homOfLE le_top) (by rw [hcoverT])
    intro i
    rw [hH d s i, Scheme.Modules.map_smul]
    have hq : (CategoryTheory.Limits.pullback p g).presheaf.map (homOfLE (show Oi i ≤ ⊤ from le_top)).op
        ((q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp)).hom d) =
        (q.appLE ⊤ (Oi i) (by simp)).hom d :=
      ConcreteCategory.congr_hom (q.appLE_map (by simp)
        (homOfLE (show Oi i ≤ ⊤ from le_top)).op) d
    rw [hq]
    congr 1
    exact (map_homOfLE_pullbackLocalSection f
      (show (U i).1 ≤ ⊤ from le_top) (s : Γ(M,⊤))).symm
  let ES := ActualCech.pushforwardTopSectionsEquiv p M
  let ET := ActualCech.pushforwardTopSectionsEquiv q P
  let E := ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D)
    ES.symm).trans H).trans ET
  have hE (d : D) (s : Γ((Scheme.Modules.pushforward p).obj M,⊤)) :
      E (d ⊗ₜ[R] s) = q.appTop.hom d •
        (show Γ(P,⊤) from pullbackLocalSection f (L := M) (U := ⊤) (s : Γ(M,⊤))) := by
    change H (d ⊗ₜ[R] ES.symm s) = _
    rw [hglobal]
    have hqtop : q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp) = q.appTop := q.appLE_eq_app
    rw [hqtop]
    rfl
  have hc := pushforwardBaseChangeHom_top_bijective_of_tensor_comparison
    p q f g CategoryTheory.Limits.pullback.condition M J
  have hg : g.appLE ⊤ ⊤ (by simp) = g.appTop := g.appLE_eq_app
  rw [← hg] at hc
  exact hc E hE

end VasiuICM

#print axioms VasiuICM.canonicalBaseChange_top_bijective_of_finite_framed_flat_cokernel
