import RequestProject.Vasiu.AbelianIdentityPrincipalJetResidue
import RequestProject.Vasiu.IdentityChartWeightedPrincipalPartsResidue

/-! # Actual invariant residues on original principal-parts pushforward sections

The same produced original chart, parameter, augmentation, and invariant
differential now give a surjective linear functional on actual pushforward
sections. Its value on the literal sheaf principal-part representatives is
the original stalk Laurent coefficient residue. Global residue reciprocity
and annihilation of global positive-divisor lifts remain separate.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The original invariant differential produces residues on the original sheaf sections. -/
theorem exists_identity_invariant_principal_parts_residue
    (s : Spec (CommRingCat.of K)) :
    ∃ (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
      (hs : s ∈ V.1) (t : Γ(A.carrier, U.1))
      (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1)),
      A.one.ker.ideal U = Ideal.span {t} ∧
      let hx : A.one s ∈ U.1 := by
        change s ∈ A.one ⁻¹ᵁ U.1
        rw [hpre]
        exact hs
      letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of K))) V.1
      letI := A.hom.sectionsAlgebra U.1
      letI := IdentityChart.coefficientAlgebra A.hom U V hUV
      letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s, hx⟩
      letI : Algebra Γ(Spec (CommRingCat.of K), V.1)
          (A.carrier.presheaf.stalk (A.one s)) :=
        ((A.carrier.presheaf.germ U.1 (A.one s) hx).hom.comp
          (IdentityChart.structureMap A.hom U V hUV)).toAlgebra
      letI : IsScalarTower Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
          (A.carrier.presheaf.stalk (A.one s)) :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      let σ := IdentityChart.augmentation A.hom A.one
        A.toCommGroupSchemeOver.one_hom U V hUV hpre
      ∃ hI : RingHom.ker σ.toRingHom = Ideal.span {t},
        ∃ τ : (A.carrier.presheaf.stalk (A.one s)) →ₐ[Γ(Spec (CommRingCat.of K), V.1)]
            Γ(Spec (CommRingCat.of K), V.1),
          (∀ c : Γ(A.carrier, U.1),
            τ (A.carrier.presheaf.germ U.1 (A.one s) hx c) = σ c) ∧
          RingHom.ker τ.toRingHom = maximalIdeal (A.carrier.presheaf.stalk (A.one s)) ∧
          ∃ (hgt : A.carrier.presheaf.germ U.1 (A.one s) hx t ∈
              nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)))
            (hJ : RingHom.ker τ.toRingHom =
              Ideal.span {A.carrier.presheaf.germ U.1 (A.one s) hx t}),
            letI : Algebra (A.carrier.presheaf.stalk (A.one s))
                (PowerSeries Γ(Spec (CommRingCat.of K), V.1)) :=
              (principalAugmentationTaylor τ hgt hJ).toRingHom.toAlgebra
            ∃ ω : Γ(A.hom.kaehler, ⊤), Scheme.Modules.IsFrameOn ω ⊤ ∧
              let g := principalAugmentationTaylorDifferential τ hgt hJ
                (KaehlerDifferential.map Γ(Spec (CommRingCat.of K), V.1)
                  Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
                  (A.carrier.presheaf.stalk (A.one s))
                  ((IdentityChart.differentialSectionsEquiv A.hom U V hUV).symm
                    (A.hom.kaehler.presheaf.map
                      (homOfLE (show U.1 ≤ ⊤ from le_top)).op ω)))
              IsUnit g ∧ ∀ n : ℕ,
                ∃ η : Γ(A.identityDivisorModule (n + 1), U.1),
                  Scheme.Modules.IsFrameOn η U.1 ∧
                  ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
                      (A.identityPrincipalPartsModule (n + 1)), V.1) ≃ₗ[
                        Γ(Spec (CommRingCat.of K), V.1)]
                        Γ(A.carrier, U.1) ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1),
                    ∃ r : Γ((Scheme.Modules.pushforward A.hom).obj
                        (A.identityPrincipalPartsModule (n + 1)), V.1) →ₗ[
                          Γ(Spec (CommRingCat.of K), V.1)] Γ(Spec (CommRingCat.of K), V.1),
                      r = (principalAugmentationWeightedJetResidue σ ht hI n g).comp E.toLinearMap ∧
                      Function.Surjective r ∧
                      ∀ c : Γ(A.carrier, U.1),
                        (A.identityPrincipalPartsModule (n + 1)).presheaf.map (homOfLE hUV).op
                          (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c)) =
                            Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection (n + 1)) U.1
                              (HSMul.hSMul (α := Γ(A.carrier, U.1))
                                (β := Γ(A.identityDivisorModule (n + 1), U.1)) c η) ∧
                        r (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c)) =
                          formalDifferentialResidue
                            (HahnSeries.single (-((n + 1 : ℕ) : ℤ))
                              (1 : Γ(Spec (CommRingCat.of K), V.1)) *
                              HahnSeries.ofPowerSeries ℤ Γ(Spec (CommRingCat.of K), V.1)
                                (principalAugmentationTaylor τ hgt hJ
                                  (A.carrier.presheaf.germ U.1 (A.one s) hx c) * g)) := by
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hIdeal, hI, τ, hg, hker, hgt, hJ,
      ω, hω, hgunit, H⟩ := A.exists_identity_invariant_principal_jet_residue s
  refine ⟨V, U, hUV, hpre, hs, t, ht, hIdeal, ?_⟩
  have hx : A.one s ∈ U.1 := by
    change s ∈ A.one ⁻¹ᵁ U.1
    rw [hpre]
    exact hs
  letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of K))) V.1
  letI := A.hom.sectionsAlgebra U.1
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s, hx⟩
  letI : Algebra Γ(Spec (CommRingCat.of K), V.1)
      (A.carrier.presheaf.stalk (A.one s)) :=
    ((A.carrier.presheaf.germ U.1 (A.one s) hx).hom.comp
      (IdentityChart.structureMap A.hom U V hUV)).toAlgebra
  letI : IsScalarTower Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
      (A.carrier.presheaf.stalk (A.one s)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  letI : Algebra (A.carrier.presheaf.stalk (A.one s))
      (PowerSeries Γ(Spec (CommRingCat.of K), V.1)) :=
    (principalAugmentationTaylor τ hgt hJ).toRingHom.toAlgebra
  let g := principalAugmentationTaylorDifferential τ hgt hJ
    (KaehlerDifferential.map Γ(Spec (CommRingCat.of K), V.1)
      Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
      (A.carrier.presheaf.stalk (A.one s))
      ((IdentityChart.differentialSectionsEquiv A.hom U V hUV).symm
        (A.hom.kaehler.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op ω)))
  refine ⟨hI, τ, hg, hker, hgt, hJ, ω, hω, hgunit, ?_⟩
  intro n
  obtain ⟨η, hη, E, r, hr, hsurj, hrep⟩ :=
    A.identity_principal_parts_weighted_residue_on_chart
      U V hUV hpre t ht hIdeal hI g hgunit n
  refine ⟨η, hη, E, r, hr, hsurj, ?_⟩
  intro c
  exact ⟨(hrep c).1, (hrep c).2.trans ((H n).2 c)⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_invariant_principal_parts_residue
