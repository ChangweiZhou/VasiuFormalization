import RequestProject.Vasiu.OriginalFieldDivisorOrderQuotient
import Mathlib.LinearAlgebra.Dimension.Constructions

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual compatible low-pole bases from normalized constants and genuine
rank-one quotient bases. The quotient bases are explicit inputs here; their
production on one neighborhood is a separate geometric step. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The native structural constants are compatible with the ACTUAL pole
filtration maps, at the level of Γ(S,top)-linear maps. -/
theorem identityDivisorBaseOrderMap_comp_constants
    {m n : ℕ} (h : m ≤ n) :
    (A.identityDivisorBaseOrderMap h).comp (A.identityDivisorBaseConstants m ⊤) =
      A.identityDivisorBaseConstants n ⊤ := by
  apply LinearMap.ext
  intro r
  have he := congrArg (fun φ : (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) ⟶ A.identityDivisorModule n => Hom.app φ (A.hom ⁻¹ᵁ ⊤) (A.hom.app ⊤ r))
    (A.unitToIdentityDivisor_comp_orderMap h)
  exact he

/-- The distinguished entries are literally 1,x and 1,x,y: the x entry in
order three is the original order inclusion applied to the order-two x.
Also records the quotient generators that distinguish the new entries. -/
theorem exists_identityDivisor_compatible_lowPole_bases
    [SmoothOfRelativeDimension 1 A.hom]
    (hconst : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (q12 : Basis (Fin 1) Γ(S,⊤)
      (Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (show 1 ≤ 2 by omega))))
    (q23 : Basis (Fin 1) Γ(S,⊤)
      (Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (show 2 ≤ 3 by omega)))) :
    ∃ (b2 : Basis (Fin 1 ⊕ Fin 1) Γ(S,⊤)
        Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
      (b3 : Basis ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) Γ(S,⊤)
        Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)),
      b2 (Sum.inl 0) = A.identityDivisorBaseConstants 2 ⊤ 1 ∧
      b3 (Sum.inl (Sum.inl 0)) = A.identityDivisorBaseConstants 3 ⊤ 1 ∧
      b3 (Sum.inl (Sum.inr 0)) =
        A.identityDivisorBaseOrderMap (show 2 ≤ 3 by omega) (b2 (Sum.inr 0)) ∧
      (LinearMap.range (A.identityDivisorBaseOrderMap (show 1 ≤ 2 by omega))).mkQ
          (b2 (Sum.inr 0)) = q12 0 ∧
      (LinearMap.range (A.identityDivisorBaseOrderMap (show 2 ≤ 3 by omega))).mkQ
          (b3 (Sum.inr 0)) = q23 0 := by
  classical
  let R := Γ(S,⊤)
  let f12 := A.identityDivisorBaseOrderMap (show 1 ≤ 2 by omega)
  let f23 := A.identityDivisorBaseOrderMap (show 2 ≤ 3 by omega)
  let e1 := LinearEquiv.ofBijective (A.identityDivisorBaseConstants 1 ⊤) hconst
  let b1 : Basis (Fin 1) R
      Γ((pushforward A.hom).obj (A.identityDivisorModule 1),⊤) :=
    (Basis.singleton (Fin 1) R).map e1
  let e12 := LinearEquiv.ofInjective f12 (A.identityDivisorBaseOrderMap_injective _)
  let b2 := (b1.map e12).sumQuot q12
  let e23 := LinearEquiv.ofInjective f23 (A.identityDivisorBaseOrderMap_injective _)
  let b3 := (b2.map e23).sumQuot q23
  have hb1 : b1 0 = A.identityDivisorBaseConstants 1 ⊤ 1 := by
    simp only [b1,Basis.map_apply,Basis.singleton_apply]
    rfl
  have hb2 (i : Fin 1) : b2 (Sum.inl i) = f12 (b1 i) := by
    simp only [b2,e12,Basis.sumQuot_inl,Basis.map_apply,LinearEquiv.ofInjective_apply]
  have hb3 (i : Fin 1 ⊕ Fin 1) : b3 (Sum.inl i) = f23 (b2 i) := by
    simp only [b3,e23,Basis.sumQuot_inl,Basis.map_apply,LinearEquiv.ofInjective_apply]
  have htwo : b2 (Sum.inl 0) = A.identityDivisorBaseConstants 2 ⊤ 1 := by
    rw [hb2,hb1]
    exact LinearMap.congr_fun (A.identityDivisorBaseOrderMap_comp_constants
      (show 1 ≤ 2 by omega)) 1
  refine ⟨b2,b3,htwo,?_,hb3 (Sum.inr 0),?_,?_⟩
  · rw [hb3,htwo]
    exact LinearMap.congr_fun (A.identityDivisorBaseOrderMap_comp_constants
      (show 2 ≤ 3 by omega)) 1
  · exact Basis.sumQuot_inr (b1.map e12) q12 0
  · exact Basis.sumQuot_inr (b2.map e23) q23 0

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorBaseOrderMap_comp_constants
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_compatible_lowPole_bases
