import RequestProject.Vasiu.IdentityChartGlobalPrincipalParts
import RequestProject.Vasiu.AbelianIdentityPrincipalJetResidue
import RequestProject.Vasiu.AbelianIdentityStalkDVR

/-! Actual global principal parts are residues of their actual identity-stalk
rational germs, with the produced global invariant differential. This theorem
constructs the chart, augmentation, domain, differential factor, normalized
Cartier frame and original pushforward quotient; it assumes no residue vanishing.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing nonZeroDivisors
namespace VasiuICM.AbelianSchemeCore

private theorem identity_chart_sections_isField {K : Type u} [Field K]
    (s : Spec (CommRingCat.of K)) (V : (Spec (CommRingCat.of K)).affineOpens)
    (hs : s ∈ V.1) : IsField Γ(Spec (CommRingCat.of K), V.1) := by
  have hVtop : V.1 = ⊤ := by
    apply top_unique
    intro x hx
    simpa only [Subsingleton.elim x s] using! hs
  rw [hVtop]
  exact isField_of_isIntegral_of_subsingleton (Spec (CommRingCat.of K))

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem identity_global_principal_part_rational_on_chart
    (s : Spec (CommRingCat.of K))
    (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (hs : s ∈ V.1) (t : Γ(A.carrier, U.1))
    (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hIdeal : A.one.ker.ideal U = Ideal.span {t}) (n : ℕ) :
    letI := A.identity_stalk_isDomain s
    letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
      let hx : A.one s ∈ U.1 := by
        change s ∈ A.one ⁻¹ᵁ U.1
        rw [hpre]
        exact hs
      letI := (identity_chart_sections_isField s V hs).toField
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
      ∀ (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
        (τ : (A.carrier.presheaf.stalk (A.one s)) →ₐ[Γ(Spec (CommRingCat.of K), V.1)]
          Γ(Spec (CommRingCat.of K), V.1)),
        (∀ c : Γ(A.carrier, U.1),
          τ (A.carrier.presheaf.germ U.1 (A.one s) hx c) = σ c) →
        ∀ (hgt : A.carrier.presheaf.germ U.1 (A.one s) hx t ∈
            nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)))
          (hJ : RingHom.ker τ.toRingHom =
            Ideal.span {A.carrier.presheaf.germ U.1 (A.one s) hx t})
          (g : PowerSeries Γ(Spec (CommRingCat.of K), V.1)),
  ∃ η : Γ(A.identityDivisorModule (n + 1), U.1),
    ∃ hη : Scheme.Modules.IsFrameOn η U.1,
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor (n + 1)) U.1
        (1 : Γ(A.carrier, U.1)) =
          HSMul.hSMul (α := Γ(A.carrier, U.1))
            (β := Γ(A.identityDivisorModule (n + 1), U.1)) (t ^ (n + 1)) η ∧
      ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
          (A.identityPrincipalPartsModule (n + 1)), V.1) ≃ₗ[Γ(Spec (CommRingCat.of K), V.1)]
          Γ(A.carrier, U.1) ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1),
        (∀ c : Γ(A.carrier, U.1),
          (A.identityPrincipalPartsModule (n + 1)).presheaf.map (homOfLE hUV).op
            (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c)) =
            Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection (n + 1)) U.1
              (HSMul.hSMul (α := Γ(A.carrier, U.1))
                (β := Γ(A.identityDivisorModule (n + 1), U.1)) c η)) ∧
        ∀ w : Γ(A.identityDivisorModule (n + 1), ⊤),
          let c := (Scheme.Modules.frameSelfEquiv η hη).symm
            ((A.identityDivisorModule (n + 1)).presheaf.map
              (homOfLE (show U.1 ≤ ⊤ from le_top)).op w)
          principalAugmentationWeightedJetResidue σ ht hI n g
            (E (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection (n + 1))
              (A.hom ⁻¹ᵁ V.1)
              ((A.identityDivisorModule (n + 1)).presheaf.map
                (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op w))) =
            formalDifferentialResidue
              (principalAugmentationFractionTaylor τ hgt hJ
                (algebraMap (A.carrier.presheaf.stalk (A.one s))
                  (FractionRing (A.carrier.presheaf.stalk (A.one s)))
                    (A.carrier.presheaf.germ U.1 (A.one s) hx c) /
                 algebraMap (A.carrier.presheaf.stalk (A.one s))
                  (FractionRing (A.carrier.presheaf.stalk (A.one s)))
                    (A.carrier.presheaf.germ U.1 (A.one s) hx t) ^ (n + 1)) *
                HahnSeries.ofPowerSeries ℤ Γ(Spec (CommRingCat.of K), V.1) g) := by
  letI := A.identity_stalk_isDomain s
  letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have hx : A.one s ∈ U.1 := by
    change s ∈ A.one ⁻¹ᵁ U.1
    rw [hpre]
    exact hs
  letI := (identity_chart_sections_isField s V hs).toField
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
  dsimp only
  intro hI τ hg hgt hJ g
  let φ : Γ(A.carrier, U.1) →ₐ[Γ(Spec (CommRingCat.of K), V.1)]
      (A.carrier.presheaf.stalk (A.one s)) :=
    { (A.carrier.presheaf.germ U.1 (A.one s) hx).hom with commutes' := fun _ => rfl }
  have hφ (c : Γ(A.carrier, U.1)) : τ (φ c) = σ c := hg c
  obtain ⟨η, hη, hcan, E, hE, hglobal⟩ :=
    A.identity_global_section_principal_parts_on_chart U V hUV hpre t ht hIdeal (n + 1)
  refine ⟨η, hη, hcan, E, hE, ?_⟩
  intro w
  rw [hglobal w]
  exact principalAugmentationWeightedJetResidue_eq_stalk_rational_residue
    σ τ φ hφ ht hgt hI hJ n g _

theorem exists_identity_global_principal_part_rational_residue
    (s : Spec (CommRingCat.of K)) :
    letI := A.identity_stalk_isDomain s
    letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
    ∃ (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
      (hs : s ∈ V.1) (t : Γ(A.carrier, U.1))
      (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1)),
      A.one.ker.ideal U = Ideal.span {t} ∧
      let hx : A.one s ∈ U.1 := by
        change s ∈ A.one ⁻¹ᵁ U.1
        rw [hpre]
        exact hs
      letI := (identity_chart_sections_isField s V hs).toField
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
                  ∃ hη : Scheme.Modules.IsFrameOn η U.1,
                    Scheme.Modules.Hom.app (A.unitToIdentityDivisor (n + 1)) U.1
                      (1 : Γ(A.carrier, U.1)) =
                        HSMul.hSMul (α := Γ(A.carrier, U.1))
                          (β := Γ(A.identityDivisorModule (n + 1), U.1)) (t ^ (n + 1)) η ∧
                    ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
                        (A.identityPrincipalPartsModule (n + 1)), V.1) ≃ₗ[Γ(Spec (CommRingCat.of K), V.1)]
                        Γ(A.carrier, U.1) ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1),
                      (∀ c : Γ(A.carrier, U.1),
                        (A.identityPrincipalPartsModule (n + 1)).presheaf.map (homOfLE hUV).op
                          (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c)) =
                          Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection (n + 1)) U.1
                            (HSMul.hSMul (α := Γ(A.carrier, U.1))
                              (β := Γ(A.identityDivisorModule (n + 1), U.1)) c η)) ∧
                      ∀ w : Γ(A.identityDivisorModule (n + 1), ⊤),
                        let c := (Scheme.Modules.frameSelfEquiv η hη).symm
                          ((A.identityDivisorModule (n + 1)).presheaf.map
                            (homOfLE (show U.1 ≤ ⊤ from le_top)).op w)
                        principalAugmentationWeightedJetResidue σ ht hI n g
                          (E (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection (n + 1))
                            (A.hom ⁻¹ᵁ V.1)
                            ((A.identityDivisorModule (n + 1)).presheaf.map
                              (homOfLE (show A.hom ⁻¹ᵁ V.1 ≤ ⊤ from le_top)).op w))) =
                          formalDifferentialResidue
                            (principalAugmentationFractionTaylor τ hgt hJ
                              (algebraMap (A.carrier.presheaf.stalk (A.one s))
                                (FractionRing (A.carrier.presheaf.stalk (A.one s)))
                                  (A.carrier.presheaf.germ U.1 (A.one s) hx c) /
                               algebraMap (A.carrier.presheaf.stalk (A.one s))
                                (FractionRing (A.carrier.presheaf.stalk (A.one s)))
                                  (A.carrier.presheaf.germ U.1 (A.one s) hx t) ^ (n + 1)) *
                              HahnSeries.ofPowerSeries ℤ Γ(Spec (CommRingCat.of K), V.1) g) := by
  letI := A.identity_stalk_isDomain s
  letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hIdeal, τ₀, hg, hb, hgt, hker, hmax⟩ :=
    A.exists_identity_stalk_aligned_regular_augmentation s
  refine ⟨V, U, hUV, hpre, hs, t, ht, hIdeal, ?_⟩
  have hx : A.one s ∈ U.1 := by
    change s ∈ A.one ⁻¹ᵁ U.1
    rw [hpre]
    exact hs
  letI := (identity_chart_sections_isField s V hs).toField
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
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  have hI : RingHom.ker σ.toRingHom = Ideal.span {t} :=
    (IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre).trans hIdeal
  let τ : (A.carrier.presheaf.stalk (A.one s)) →ₐ[Γ(Spec (CommRingCat.of K), V.1)]
      Γ(Spec (CommRingCat.of K), V.1) := { τ₀ with commutes' := hb }
  have hJ : RingHom.ker τ.toRingHom =
      Ideal.span {A.carrier.presheaf.germ U.1 (A.one s) hx t} := hker.trans hmax
  let φ : Γ(A.carrier, U.1) →ₐ[Γ(Spec (CommRingCat.of K), V.1)]
      (A.carrier.presheaf.stalk (A.one s)) :=
    { (A.carrier.presheaf.germ U.1 (A.one s) hx).hom with commutes' := fun _ => rfl }
  have hφ (c : Γ(A.carrier, U.1)) : τ (φ c) = σ c := hg c
  refine ⟨hI, τ, hg, hker, hgt, hJ, ?_⟩
  letI : Algebra (A.carrier.presheaf.stalk (A.one s))
      (PowerSeries Γ(Spec (CommRingCat.of K), V.1)) :=
    (principalAugmentationTaylor τ hgt hJ).toRingHom.toAlgebra
  obtain ⟨ω, hω, Φ, hΦ⟩ := A.exists_identity_stalk_differential_frame_on_chart s V U hUV hx
  refine ⟨ω, hω, ?_⟩
  let g := principalAugmentationTaylorDifferential τ hgt hJ
    (KaehlerDifferential.map Γ(Spec (CommRingCat.of K), V.1)
      Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
      (A.carrier.presheaf.stalk (A.one s))
      ((IdentityChart.differentialSectionsEquiv A.hom U V hUV).symm
        (A.hom.kaehler.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op ω)))
  have hgunit : IsUnit g := by
    change IsUnit (principalAugmentationTaylorDifferential τ hgt hJ _)
    rw [← hΦ]
    exact principalAugmentationTaylorDifferential_frame_isUnit τ hgt hJ Φ
  refine ⟨hgunit, ?_⟩
  intro n
  exact A.identity_global_principal_part_rational_on_chart
    s V U hUV hpre hs t ht hIdeal n hI τ hg hgt hJ g

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_global_principal_part_rational_residue

#print axioms VasiuICM.AbelianSchemeCore.identity_global_principal_part_rational_on_chart
