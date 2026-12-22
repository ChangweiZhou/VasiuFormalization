import RequestProject.Vasiu.IdentityDivisorFinrankDefect
import Mathlib.AlgebraicGeometry.Properties

/-! # The actual numerical defect formula for an abelian curve over a field

The principal-parts basis is produced on the whole original field base: the
constructed nonempty base neighborhood is top because Spec K has one point.
All dimensions use the original global coefficient ring, canonically K.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The existing local coefficient construction gives an actual global basis over a field. -/
theorem identityPrincipalParts_field_global_basis (n : ℕ) :
    Nonempty (Module.Basis (Fin n) Γ(Spec (CommRingCat.of K), ⊤)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), ⊤)) := by
  let s : Spec (CommRingCat.of K) := Classical.choice inferInstance
  obtain ⟨V, hs, H⟩ := A.exists_identity_principal_parts_pushforward_basis s
  have hV : V.1 = ⊤ := by
    apply top_unique
    intro x hx
    have hxs : x = s := Subsingleton.elim _ _
    simpa only [hxs] using! hs
  exact (congrArg (fun U : (Spec (CommRingCat.of K)).Opens =>
    Nonempty (Module.Basis (Fin n) Γ(Spec (CommRingCat.of K), U)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), U))) hV).mp
    (H n)

/-- The actual derived obstruction image gives the exact dimension deficit. -/
theorem identityDivisor_field_finrank_defect (n : ℕ) :
    finrank Γ(Spec (CommRingCat.of K), ⊤)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), ⊤) +
      finrank Γ(Spec (CommRingCat.of K), ⊤)
        (A.identityPrincipalPartsBaseDerivedLinear n ⊤).range = n + 1 := by
  obtain ⟨b⟩ := A.identityPrincipalParts_field_global_basis n
  exact A.identityDivisor_finrank_defect_of_basis n
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of K))⟩
    (isField_of_isIntegral_of_subsingleton (Spec (CommRingCat.of K))) b

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_field_global_basis
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_field_finrank_defect
