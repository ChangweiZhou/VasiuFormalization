import RequestProject.Vasiu.OriginalCompatibleLowPoleBases
import RequestProject.Vasiu.OriginalLowOrderQuotientCommonBasis
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
/-- Names the precise compatible basis conclusion, retaining literal unit and order-map entries. -/
def HasCompatibleLowPoleBases {S : Scheme.{u}} (C : AbelianSchemeCore S) : Prop :=
  ∃ (b2 : Basis (Fin 1 ⊕ Fin 1) Γ(S,⊤)
      Γ((pushforward C.hom).obj (C.identityDivisorModule 2),⊤))
    (b3 : Basis ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) Γ(S,⊤)
      Γ((pushforward C.hom).obj (C.identityDivisorModule 3),⊤)),
    b2 (Sum.inl 0) = C.identityDivisorBaseConstants 2 ⊤ 1 ∧
    b3 (Sum.inl (Sum.inl 0)) = C.identityDivisorBaseConstants 3 ⊤ 1 ∧
    b3 (Sum.inl (Sum.inr 0)) =
      C.identityDivisorBaseOrderMap (show 2 ≤ 3 by omega) (b2 (Sum.inr 0))


theorem has_compatible_lowPole_bases_of_quotients {S : Scheme.{u}}
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
    (hconst : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (h12 : Nonempty (Basis (Fin 1) Γ(S,⊤)
      (A.identityDivisorPositiveOrderQuotient (Nat.zero_le 1))))
    (h23 : Nonempty (Basis (Fin 1) Γ(S,⊤)
      (A.identityDivisorPositiveOrderQuotient (Nat.le_succ 1)))) :
    HasCompatibleLowPoleBases A := by
  obtain ⟨q12⟩ := h12
  obtain ⟨q23⟩ := h23
  obtain ⟨b2,b3,h2,h3,hx,hq2,hq3⟩ :=
    A.exists_identityDivisor_compatible_lowPole_bases hconst q12 q23
  exact ⟨b2,b3,h2,h3,hx⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.has_compatible_lowPole_bases_of_quotients
