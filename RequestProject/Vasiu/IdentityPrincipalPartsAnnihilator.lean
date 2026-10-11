import RequestProject.Vasiu.IdentityPrincipalPartsSheafSections

/-! # The identity power annihilates actual principal-parts sections

On each produced original affine Cartier chart, every element of the
actual nth identity ideal annihilates the actual principal-parts sheaf
section module. This retains the original ideal, scalar action and sheaf.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem exists_identity_principal_parts_annihilator
    [SmoothOfRelativeDimension 1 A.hom] (n : ℕ) (x : A.carrier) :
    ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
      ∀ a ∈ (A.one.ker ^ n).ideal U,
        ∀ z : Γ(A.identityPrincipalPartsModule n, U.1), a • z = 0 := by
  obtain ⟨U, hx, t, ht, hI, η, hη, E, hE⟩ :=
    A.identity_principal_parts_sheaf_sections n x
  refine ⟨U, hx, ?_⟩
  have hpower : (A.one.ker ^ n).ideal U = Ideal.span {t ^ n} := by
    change (A.one.ker.ideal U) ^ n = _
    rw [hI, Ideal.span_singleton_pow]
  intro a ha z
  apply E.injective
  rw [map_smul, map_zero]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (E z)
  rw [← hb]
  change Ideal.Quotient.mk (Ideal.span {t ^ n}) (a * b) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((Ideal.span {t ^ n}).mul_mem_right b (hpower ▸ ha))

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_principal_parts_annihilator
