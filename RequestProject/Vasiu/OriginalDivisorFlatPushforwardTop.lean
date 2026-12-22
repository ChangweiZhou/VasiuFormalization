import RequestProject.Vasiu.FiniteFramedFlatH0BaseChange
import RequestProject.Vasiu.OriginalDivisorFiniteFlatCechCover
import RequestProject.Vasiu.OriginalIdentityDivisorPullbackIso
import RequestProject.Vasiu.ActualCechPushforwardTop

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original-divisor pushforward-top
sections commute with FLAT affine base change. The finite cover and divisor
comparison are produced. The equivalence has a literal global pure-tensor
formula and preserves the chosen actual effective-divisor comparison.
No arbitrary-base-change or finite-locally-free conclusion is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
namespace VasiuICM
open Scheme.Modules

/-- An actual module-sheaf isomorphism induces a base-linear section equivalence. -/
def moduleIsoBaseSectionsEquiv {Y T : Scheme.{u}} (q : Y ⟶ T)
    {M N : Y.Modules} (J : M ≅ N) (U : Y.Opens) :
    ActualCech.baseSections q M U ≃ₗ[Γ(T,⊤)] ActualCech.baseSections q N U where
  toFun := Hom.app J.hom U
  invFun := Hom.app J.inv U
  left_inv := AnthropicModuleFramePullback.iso_inv_hom_app_apply J U
  right_inv := AnthropicModuleFramePullback.iso_inv_hom_app_apply J.symm U
  map_add' := fun _ _ => map_add _ _ _
  map_smul' r s := by
    dsimp only [ActualCech.baseSections] at s ⊢
    change Hom.app J.hom U ((q.appLE ⊤ U (by simp)).hom r • (s : Γ(M,U))) = _
    exact Hom.app_smul J.hom ((q.appLE ⊤ U (by simp)).hom r) s

namespace AbelianSchemeCore
variable {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
    (g : T ⟶ S) [Flat g]

/-- Native original positive-divisor pushforward-top sections under flat affine base change. -/
theorem exists_identityDivisor_flat_pushforwardTop_equiv (n : ℕ) :
    let f := CategoryTheory.Limits.pullback.fst A.hom g
    let B := A.baseChange g
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ J : (Scheme.Modules.pullback f).obj (A.identityDivisorModule n) ≅
        B.identityDivisorModule n,
      Hom.app J.hom ⊤
        (Hom.app (pullbackEffectiveMap f (A.identityDivisorModule n)
          (A.unitToIdentityDivisor n)) ⊤ (1 : Γ(B.carrier,⊤))) =
        Hom.app (B.unitToIdentityDivisor n) ⊤ (1 : Γ(B.carrier,⊤)) ∧
      ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)]
          Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n),⊤)
          ≃ₗ[Γ(T,⊤)]
          Γ((Scheme.Modules.pushforward B.hom).obj (B.identityDivisorModule n),⊤),
        ∀ (d : Γ(T,⊤))
          (s : Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n),⊤)),
          E (d ⊗ₜ[Γ(S,⊤)] s) =
            B.hom.appTop.hom d • Hom.app J.hom ⊤
              (pullbackLocalSection f (s : Γ(A.identityDivisorModule n,⊤))) := by
  classical
  dsimp only
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  let q := B.hom
  let M := A.identityDivisorModule n
  let P := (Scheme.Modules.pullback f).obj M
  let N := B.identityDivisorModule n
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  have hflat : Module.Flat R D :=
    g.flat_appLE (isAffineOpen_top S) (isAffineOpen_top T) (by simp)
  obtain ⟨I,U,η,hcover,hη,haff,hflatCharts⟩ :=
    A.exists_identityDivisor_finite_affine_framed_cover n
  obtain ⟨H,hH⟩ := ActualCech.exists_finite_framed_flat_H0_baseChange
    A.hom g M U hcover η hη haff hflat
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso g n
  let Oi := fun i : I => f ⁻¹ᵁ (U i).1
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

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.moduleIsoBaseSectionsEquiv
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_flat_pushforwardTop_equiv
