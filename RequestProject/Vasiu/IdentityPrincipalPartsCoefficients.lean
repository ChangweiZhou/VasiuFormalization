import RequestProject.Vasiu.IdentityDivisorLocalPrincipalParts
import RequestProject.Vasiu.AbelianIdentityJetCoordinates

/-! # Unique coefficients of actual local identity principal parts

On the same produced original identity chart, the evaluated principal-parts
quotient has exactly n coefficients in the original base-chart ring. The
inverse is the class of the actual truncated polynomial times a produced
positive-divisor frame. This remains a local statement and supplies no
global liftability or positive-divisor cohomology premise.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors
open scoped BigOperators

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual original identity chart gives unique base coefficients for
all evaluated principal parts, with their literal polynomial representatives. -/
theorem exists_identity_principal_parts_coefficients (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1),
      s ∈ V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        letI := IdentityChart.coefficientAlgebra A.hom U V hUV
        ∀ n : ℕ,
          letI : Module Γ(Spec (CommRingCat.of R), V.1)
              (A.identityLocalPrincipalParts n U.1) :=
            Module.compHom _ (algebraMap Γ(Spec (CommRingCat.of R), V.1)
              Γ(A.carrier, U.1))
          letI : IsScalarTower Γ(Spec (CommRingCat.of R), V.1)
              Γ(A.carrier, U.1) (A.identityLocalPrincipalParts n U.1) :=
            IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
          ∃ η : Γ(A.identityDivisorModule n, U.1),
            Scheme.Modules.IsFrameOn η U.1 ∧
            ∃ E : A.identityLocalPrincipalParts n U.1
                ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
                  (Fin n → Γ(Spec (CommRingCat.of R), V.1)),
              ∀ a : Fin n → Γ(Spec (CommRingCat.of R), V.1),
                E.symm a = Submodule.Quotient.mk
                  (HSMul.hSMul (α := Γ(A.carrier, U.1))
                    (β := Γ(A.identityDivisorModule n, U.1))
                    (∑ i : Fin n,
                      algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1)
                        (a i) * t ^ (i : ℕ)) η) := by
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hI, hdf, hjets⟩ :=
    A.exists_identity_truncated_jet_coordinates s
  refine ⟨V, U, hUV, hpre, hs, t, ht, hI, ?_⟩
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  intro n
  letI : Module Γ(Spec (CommRingCat.of R), V.1)
      (A.identityLocalPrincipalParts n U.1) :=
    Module.compHom _ (algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1))
  letI : IsScalarTower Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.carrier, U.1) (A.identityLocalPrincipalParts n U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hpow : (A.one.ker ^ n).ideal U = Ideal.span {t ^ n} := by
    change (A.one.ker.ideal U) ^ n = Ideal.span {t ^ n}
    rw [hI, Ideal.span_singleton_pow]
  let ξ := (A.one.ker ^ n).regularEquationSection U (t ^ n) hpow
  have hξ : Scheme.Modules.IsFrameOn ξ U.1 :=
    (A.one.ker ^ n).isFrameOn_regularEquationSection U
      ((nonZeroDivisors Γ(A.carrier, U.1)).pow_mem ht n) hpow
  let η : Γ(A.identityDivisorModule n, U.1) := Scheme.Modules.dualFrame ξ hξ
  have hη : Scheme.Modules.IsFrameOn η U.1 := Scheme.Modules.isFrameOn_dualFrame ξ hξ
  have hcan : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1
      (1 : Γ(A.carrier, U.1)) =
      HSMul.hSMul (α := Γ(A.carrier, U.1))
        (β := Γ(A.identityDivisorModule n, U.1)) (t ^ n) η := by
    change Scheme.Modules.Hom.app (A.one.ker ^ n).unitToDualModules U.1
      (1 : Γ(A.carrier, U.1)) = _
    rw [(A.one.ker ^ n).unitToDualModules_app_one_dualFrame ξ hξ]
    rw [(A.one.ker ^ n).toModulesι_regularEquationSection U (t ^ n) hpow]
  let E₀ : A.identityLocalPrincipalParts n U.1 ≃ₗ[Γ(A.carrier, U.1)]
      Γ(A.carrier, U.1) ⧸ Ideal.span {t ^ n} :=
    Scheme.Modules.unitMapPrincipalPartsEquiv
      (A.unitToIdentityDivisor n) η hη (t ^ n) hcan
  have hE₀ (r : Γ(A.carrier, U.1)) :
      E₀ (Submodule.Quotient.mk
        (HSMul.hSMul (α := Γ(A.carrier, U.1))
          (β := Γ(A.identityDivisorModule n, U.1)) r η)) =
        Ideal.Quotient.mk (Ideal.span {t ^ n}) r :=
    Scheme.Modules.unitMapPrincipalPartsEquiv_mk_smul
      (A.unitToIdentityDivisor n) η hη (t ^ n) hcan r
  let E₁ := (Submodule.quotEquivOfEq (Ideal.span {t ^ n})
    ((A.one.ker ^ n).ideal U) hpow.symm).restrictScalars
      Γ(Spec (CommRingCat.of R), V.1)
  have hE₁ (r : Γ(A.carrier, U.1)) :
      E₁ (Ideal.Quotient.mk (Ideal.span {t ^ n}) r) =
        Ideal.Quotient.mk ((A.one.ker ^ n).ideal U) r :=
    Submodule.quotEquivOfEq_mk _ _ hpow.symm r
  obtain ⟨Φ, hΦ⟩ := hjets n
  let E : A.identityLocalPrincipalParts n U.1
      ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)] (Fin n → Γ(Spec (CommRingCat.of R), V.1)) :=
    ((E₀.restrictScalars Γ(Spec (CommRingCat.of R), V.1)).trans E₁).trans Φ
  refine ⟨η, hη, E, ?_⟩
  intro a
  apply E.injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  change Φ (E₁ (E₀ (Submodule.Quotient.mk _))) = a
  rw [hE₀, hE₁]
  rw [← hΦ a]
  exact Φ.apply_symm_apply a

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_principal_parts_coefficients
