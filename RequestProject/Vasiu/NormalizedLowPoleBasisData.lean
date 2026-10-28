import RequestProject.Vasiu.OriginalNormalizedLowPoleBases

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

/-- Exact prescribed-entry basis data; naming this proposition avoids
re-elaborating the nested native module types in localized consumers. -/
def HasPrescribedLowPoleBases {S : Scheme.{u}} (A : AbelianSchemeCore S)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)) : Prop :=
  ∃ (b2 : Basis (Fin 1 ⊕ Fin 1) Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (b3 : Basis ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)),
    b2 (Sum.inl 0) = A.identityDivisorBaseConstants 2 ⊤ 1 ∧
    b2 (Sum.inr 0) = x ∧
    b3 (Sum.inl (Sum.inl 0)) = A.identityDivisorBaseConstants 3 ⊤ 1 ∧
    b3 (Sum.inl (Sum.inr 0)) =
      A.identityDivisorBaseOrderMap (show 2 ≤ 3 by omega) x ∧
    b3 (Sum.inr 0) = y

end VasiuICM.AbelianSchemeCore
