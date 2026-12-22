import RequestProject.Vasiu.OriginalDivisorOrderPullbackCompatibility
import RequestProject.Vasiu.OriginalFieldDivisorOrderQuotient
import RequestProject.Vasiu.LocalizedPositiveArbitraryBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
open Scheme.Modules

/-- Upgrade precisely the top effective-unit readback retained by native H0
comparisons, without changing their chosen divisor isomorphism. -/
theorem pullback_unit_square_of_effective_top
    {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) (N : Y.Modules)
    (μ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (ν : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ N)
    (J : (Scheme.Modules.pullback f).obj M ≅ N)
    (h : Hom.app J.hom ⊤
      (Hom.app (pullbackEffectiveMap f M μ) ⊤ (1 : Γ(Y,⊤))) =
        Hom.app ν ⊤ (1 : Γ(Y,⊤))) :
    (Scheme.Modules.pullback f).map μ ≫ J.hom = (pullbackUnitIso f).hom ≫ ν := by
  have heff : pullbackEffectiveMap f M μ ≫ J.hom = ν := by
    apply globalSectionHomEquiv.symm.injective
    exact h
  calc
    _ = (pullbackUnitIso f).hom ≫ (pullbackEffectiveMap f M μ ≫ J.hom) := by
      simp only [pullbackEffectiveMap,Category.assoc,Iso.hom_inv_id_assoc]
    _ = _ := by rw [heff]

namespace AbelianSchemeCore
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom] (g : T ⟶ S)

/-- The native positive H0 tensor comparisons intertwine the ACTUAL order
maps, over the literal global-section coefficient rings. No flatness of g,
no identification of Γ(Spec K,top) with K, and no new choices of divisor J. -/
theorem exists_identityDivisorBaseOrderMap_tensor_square
    {m n : ℕ} (h : m ≤ n)
    (hm : PositiveNativeH0Comparison A g m)
    (hn : PositiveNativeH0Comparison A g n) :
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ (Em : Γ(T,⊤) ⊗[Γ(S,⊤)]
          Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (m+1)),⊤)
          ≃ₗ[Γ(T,⊤)]
          Γ((Scheme.Modules.pushforward (A.baseChange g).hom).obj
            ((A.baseChange g).identityDivisorModule (m+1)),⊤))
      (En : Γ(T,⊤) ⊗[Γ(S,⊤)]
          Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)
          ≃ₗ[Γ(T,⊤)]
          Γ((Scheme.Modules.pushforward (A.baseChange g).hom).obj
            ((A.baseChange g).identityDivisorModule (n+1)),⊤)),
      ∀ z, En ((A.identityDivisorBaseOrderMap
          (Nat.add_le_add_right h 1)).baseChange Γ(T,⊤) z) =
        (A.baseChange g).identityDivisorBaseOrderMap
          (Nat.add_le_add_right h 1) (Em z) := by
  classical
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨Jm, hJm, Em, hEm⟩ := hm
  obtain ⟨Jn, hJn, En, hEn⟩ := hn
  have hUm := pullback_unit_square_of_effective_top f
    (A.identityDivisorModule (m+1)) (B.identityDivisorModule (m+1))
    (A.unitToIdentityDivisor (m+1)) (B.unitToIdentityDivisor (m+1)) Jm hJm
  have hUn := pullback_unit_square_of_effective_top f
    (A.identityDivisorModule (n+1)) (B.identityDivisorModule (n+1))
    (A.unitToIdentityDivisor (n+1)) (B.unitToIdentityDivisor (n+1)) Jn hJn
  have hsquare := A.identityDivisorOrderMap_pullback_compatibility g
    (Nat.add_le_add_right h 1) Jm Jn hUm hUn
  refine ⟨Em, En, ?_⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero,LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,LinearEquiv.map_add,hx,hy]
  | tmul d s =>
    rw [LinearMap.baseChange_tmul,hEn,hEm]
    change B.hom.appTop.hom d • Hom.app Jn.hom ⊤
        (pullbackLocalSection f (Hom.app (A.identityDivisorOrderMap
          (Nat.add_le_add_right h 1)) ⊤
          (s : Γ(A.identityDivisorModule (m+1),⊤)))) =
      Hom.app (B.identityDivisorOrderMap (Nat.add_le_add_right h 1)) ⊤
        (B.hom.appTop.hom d • Hom.app Jm.hom ⊤
          (pullbackLocalSection f (s : Γ(A.identityDivisorModule (m+1),⊤))))
    rw [Hom.app_smul]
    apply congrArg (fun v => B.hom.appTop.hom d • v)
    have he := congrArg (fun μ => Hom.app μ ⊤
      (pullbackLocalSection f (s : Γ(A.identityDivisorModule (m+1),⊤)))) hsquare
    change Hom.app Jn.hom ⊤
        (Hom.app ((Scheme.Modules.pullback f).map
          (A.identityDivisorOrderMap (Nat.add_le_add_right h 1))) ⊤
          (pullbackLocalSection f (s : Γ(A.identityDivisorModule (m+1),⊤)))) =
      Hom.app (B.identityDivisorOrderMap (Nat.add_le_add_right h 1)) ⊤
        (Hom.app Jm.hom ⊤
          (pullbackLocalSection f (s : Γ(A.identityDivisorModule (m+1),⊤)))) at he
    have hp := pullbackLocalSection_app f
      (A.identityDivisorOrderMap (Nat.add_le_add_right h 1))
      (s : Γ(A.identityDivisorModule (m+1),⊤))
    change pullbackLocalSection f (Hom.app (A.identityDivisorOrderMap
      (Nat.add_le_add_right h 1)) ⊤ s) =
      Hom.app ((Scheme.Modules.pullback f).map (A.identityDivisorOrderMap
        (Nat.add_le_add_right h 1))) ⊤ (pullbackLocalSection f s) at hp
    exact (congrArg (Hom.app Jn.hom ⊤) hp).trans he

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisorBaseOrderMap_tensor_square
