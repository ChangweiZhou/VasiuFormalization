import RequestProject.Vasiu.IdentityChartPushforwardCoefficients
import RequestProject.Vasiu.AffineIdentityChartRefinement
import RequestProject.Vasiu.IdentityPrincipalPartsChartRestriction
import RequestProject.Vasiu.IdentityPrincipalPartsPolynomialRestriction
import RequestProject.Reuse.AnthropicAffineSectionBases

/-! # Compatible bases of the actual principal-parts pushforward

The same n original sections form a basis after restriction to every base
subopen. Affine base refinement preserves the original parameter and frame;
the actual sheaf gluing theorem supplies arbitrary subopens.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors
open scoped BigOperators

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)

theorem identity_principal_parts_pushforward_compatible_basis_on_chart
    (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier, U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) (n : ℕ)
    (η : Γ(A.identityDivisorModule n, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1)
    (hcan : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier, U.1)) =
      HSMul.hSMul (α := Γ(A.carrier, U.1))
        (β := Γ(A.identityDivisorModule n, U.1)) (t ^ n) η) :
    let M := (Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n)
    ∃ e : Fin n → Γ(M, V.1), ∀ (W : S.Opens) (hWV : W ≤ V.1),
      ∃ b : Module.Basis (Fin n) Γ(S, W) Γ(M, W),
        ∀ i, b i = M.presheaf.map (homOfLE hWV).op (e i) := by
  classical
  let P := A.identityPrincipalPartsModule n
  let M := (Scheme.Modules.pushforward A.hom).obj P
  obtain ⟨E, hE⟩ := A.identity_principal_parts_pushforward_coefficients_on_chart
    U V hUV hpre t ht hI n η hη hcan
  let e : Fin n → Γ(M, V.1) := fun i => E.symm (Pi.single i 1)
  refine ⟨e, Scheme.Modules.forall_exists_basis_map_eq_of_forall_isAffineOpen M e ?_⟩
  intro W hWV hW
  let W' : S.affineOpens := ⟨W, hW⟩
  obtain ⟨U', hU'eq, hU'U, hU'W, hpre'⟩ :=
    IdentityChart.exists_affine_identity_refinement A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V W' hpre hWV
  let t' := A.carrier.presheaf.map (homOfLE hU'U).op t
  let η' := (A.identityDivisorModule n).presheaf.map (homOfLE hU'U).op η
  obtain ⟨ht', hI', hη', hcan'⟩ :=
    A.identity_principal_parts_chart_restriction U U' hU'U t ht hI n η hη hcan
  obtain ⟨E', hE'⟩ := A.identity_principal_parts_pushforward_coefficients_on_chart
    U' W' hU'W hpre' t' ht' hI' n η' hη' hcan'
  refine ⟨(Pi.basisFun Γ(S, W) (Fin n)).map E'.symm, ?_⟩
  intro i
  simp only [Module.Basis.map_apply, Pi.basisFun_apply]
  apply (A.identityPrincipalParts_restriction_bijective W U'.1 hU'W hpre' n).1
  have hc (z : Γ(M, V.1)) :
      P.presheaf.map (homOfLE hU'W).op (M.presheaf.map (homOfLE hWV).op z) =
        P.presheaf.map (homOfLE hU'U).op (P.presheaf.map (homOfLE hUV).op z) := by
    change P.presheaf.map (homOfLE hU'W).op
        (P.presheaf.map (homOfLE (A.hom.preimage_mono hWV)).op z) = _
    rw [Scheme.Modules.RGlue.res_res, Scheme.Modules.RGlue.res_res]
  change P.presheaf.map (homOfLE hU'W).op (E'.symm (Pi.single i 1)) =
    P.presheaf.map (homOfLE hU'W).op (M.presheaf.map (homOfLE hWV).op (E.symm (Pi.single i 1)))
  rw [hE', hc, hE]
  have hai (j : Fin n) :
      S.presheaf.map (homOfLE hWV).op ((Pi.single i (1 : Γ(S, V.1)) : Fin n → Γ(S, V.1)) j) =
        (Pi.single i (1 : Γ(S, W)) : Fin n → Γ(S, W)) j := by
    by_cases hij : i = j <;> simp [Pi.single_apply, hij]
  simpa only [hai] using!
    (A.identityPrincipalParts_projected_polynomial_restrict U.1 U'.1 V.1 W
      hU'U hWV hUV hU'W n (Pi.single i 1) t η).symm

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identity_principal_parts_pushforward_compatible_basis_on_chart
