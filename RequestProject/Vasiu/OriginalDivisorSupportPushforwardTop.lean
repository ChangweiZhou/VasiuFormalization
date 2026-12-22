import RequestProject.Vasiu.FiniteFramedH0FlatCokernel
import RequestProject.Vasiu.OriginalPositiveCechCokernelFlat
import RequestProject.Vasiu.OriginalDivisorFlatPushforwardTop

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    [IsNoetherianRing Γ(S,⊤)]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
    (g : T ⟶ S)

/-- The actual original positive-divisor comparison under ARBITRARY affine
base change, with literal global pure-tensor and effective-unit readbacks. -/
theorem exists_identityDivisor_support_pushforwardTop_equiv
    (n : ℕ)
    (O : A.carrier.affineOpens) (hO : A.one ⁻¹ᵁ O.1 = ⊤)
    (η : Γ(A.identityDivisorModule 1,O.1)) (hη : IsFrameOn η O.1)
    (z : Γ(A.identityPrincipalPartsModule 1,⊤))
    (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) O.1 η)
    {κ : Type u} [Fintype κ] (U : Option κ → A.carrier.affineOpens)
    (hcover : (⨆ i, (U i).1) = ⊤) (hpre : A.one ⁻¹ᵁ (U none).1 = ⊤)
    (hoff : ∀ (i : κ) (Z : A.carrier.Opens), Z ≤ (U (some i)).1 →
      ∀ z : Γ(A.identityPrincipalPartsModule (n+1),Z), z = 0)
    {τ : Type v} (b : Module.Basis τ Γ(S,⊤)
      (ActualCech.baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤))
    (ξ : ∀ i, Γ(A.identityDivisorModule (n+1),(U i).1))
    (hξ : ∀ i, IsFrameOn (ξ i) (U i).1) :
    let f := CategoryTheory.Limits.pullback.fst A.hom g
    let B := A.baseChange g
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ J : (Scheme.Modules.pullback f).obj (A.identityDivisorModule (n+1)) ≅
        B.identityDivisorModule (n+1),
      Hom.app J.hom ⊤
        (Hom.app (pullbackEffectiveMap f (A.identityDivisorModule (n+1))
          (A.unitToIdentityDivisor (n+1))) ⊤ (1 : Γ(B.carrier,⊤))) =
        Hom.app (B.unitToIdentityDivisor (n+1)) ⊤ (1 : Γ(B.carrier,⊤)) ∧
      ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)]
          Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)
          ≃ₗ[Γ(T,⊤)]
          Γ((Scheme.Modules.pushforward B.hom).obj (B.identityDivisorModule (n+1)),⊤),
        ∀ (d : Γ(T,⊤))
          (s : Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)),
          E (d ⊗ₜ[Γ(S,⊤)] s) =
            B.hom.appTop.hom d • Hom.app J.hom ⊤
              (pullbackLocalSection f (s : Γ(A.identityDivisorModule (n+1),⊤))) := by
  classical
  dsimp only
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  let q := B.hom
  let M := A.identityDivisorModule (n+1)
  let P := (Scheme.Modules.pullback f).obj M
  let N := B.identityDivisorModule (n+1)
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  let w : A.PrincipalPartsCechWitness 1 ⊤ (fun i => (U i).1) (fun _ => le_top) z :=
    Classical.choice (A.exists_principalPartsCechWitness 1 ⊤
      (fun i => (U i).1) (fun _ => le_top) (fun i => (U i).2) z)
  have hterms := A.identityDivisor_support_C0_C1_flat (n+1) U hoff hcover hpre b
  have hQ := A.identityDivisor_positive_support_firstCokernel_flat
    O hO η hη z hz U hcover hpre w n hoff b
  obtain ⟨H,hH⟩ := ActualCech.exists_finite_framed_H0_baseChange_of_flat_cokernel
    A.hom g M U hcover ξ hξ
      (fun i j => A.identityDivisor_affine_intersection (U i) (U j)) hterms.2 hQ
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso g (n+1)
  let Oi := fun i : Option κ => f ⁻¹ᵁ (U i).1
  have hcoverT : iSup Oi = ⊤ := f.iSup_preimage_eq_top hcover
  have hglobal (d : D) (s : ActualCech.baseSections A.hom M ⊤) :
      H (d ⊗ₜ[R] s) = (q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp)).hom d •
        pullbackLocalSection f (s : Γ(M,⊤)) := by
    let F : TopCat.Sheaf Ab B.carrier := ⟨P.presheaf,P.isSheaf⟩
    apply F.eq_of_locally_eq' Oi ⊤ (fun i => homOfLE le_top) (by rw [hcoverT])
    intro i
    rw [hH d s i, Scheme.Modules.map_smul]
    have hq : (CategoryTheory.Limits.pullback A.hom g).presheaf.map (homOfLE (show Oi i ≤ ⊤ from le_top)).op
        ((q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp)).hom d) =
        (q.appLE ⊤ (Oi i) (by simp)).hom d :=
      ConcreteCategory.congr_hom (q.appLE_map (by simp)
        (homOfLE (show Oi i ≤ ⊤ from le_top)).op) d
    rw [hq]
    congr 1
    exact (map_homOfLE_pullbackLocalSection f
      (show (U i).1 ≤ ⊤ from le_top) (s : Γ(M,⊤))).symm
  let ES := ActualCech.pushforwardTopSectionsEquiv A.hom M
  let ET := ActualCech.pushforwardTopSectionsEquiv q N
  let EJ := moduleIsoBaseSectionsEquiv q J ⊤
  let E := (((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D)
    ES.symm).trans H).trans EJ).trans ET
  refine ⟨J,hJ,E,?_⟩
  intro d s
  change Hom.app J.hom ⊤ (H (d ⊗ₜ[R] ES.symm s)) = _
  rw [hglobal]
  have hqtop : q.appLE ⊤ (f ⁻¹ᵁ ⊤) (by simp) = q.appTop := q.appLE_eq_app
  rw [hqtop, Hom.app_smul]
  rfl

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_support_pushforwardTop_equiv
