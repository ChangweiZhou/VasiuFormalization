import RequestProject.Vasiu.AbelianIdentityStalkAlignedParameter
import RequestProject.Vasiu.AbelianIdentityStalkDifferentialFrame
import RequestProject.Vasiu.PrincipalAugmentationTaylorNaturality
import RequestProject.Vasiu.PrincipalAugmentationTaylorDifferential
import RequestProject.Vasiu.PrincipalAugmentationWeightedResidue

/-! # Surjective actual invariant-differential residues on original principal jets

One original chart supplies both the regular affine equation and its actual
stalk germ. Its actual augmentation and Taylor maps agree. The original
global invariant differential supplies the proved unit factor, so every
positive-length actual augmentation quotient has a surjective residue
functional, with its literal stalk Laurent coefficient formula.

This is local principal-jet residue geometry, not global reciprocity or a
nonzero connecting cohomology class.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The original invariant differential produces actual surjective jet residues. -/
theorem exists_identity_invariant_principal_jet_residue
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
                Function.Surjective (principalAugmentationWeightedJetResidue σ ht hI n g) ∧
                ∀ c : Γ(A.carrier, U.1),
                  principalAugmentationWeightedJetResidue σ ht hI n g
                    (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c) =
                    formalDifferentialResidue
                      (HahnSeries.single (-((n + 1 : ℕ) : ℤ))
                        (1 : Γ(Spec (CommRingCat.of K), V.1)) *
                        HahnSeries.ofPowerSeries ℤ Γ(Spec (CommRingCat.of K), V.1)
                          (principalAugmentationTaylor τ hgt hJ
                            (A.carrier.presheaf.germ U.1 (A.one s) hx c) * g)) := by
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hIdeal, τ₀, hg, hb, hgt, hker, hmax⟩ :=
    A.exists_identity_stalk_aligned_regular_augmentation s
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
  refine ⟨hgunit, fun n => ⟨principalAugmentationWeightedJetResidue_surjective σ ht hI n g hgunit, ?_⟩⟩
  intro c
  rw [principalAugmentationWeightedJetResidue_mk_eq_laurent]
  have hT := principalAugmentationTaylor_naturality σ τ φ hφ ht hgt hI hJ c
  change _ = formalDifferentialResidue (HahnSeries.single (-((n + 1 : ℕ) : ℤ))
                        (1 : Γ(Spec (CommRingCat.of K), V.1)) *
    HahnSeries.ofPowerSeries ℤ Γ(Spec (CommRingCat.of K), V.1)
      (principalAugmentationTaylor τ hgt hJ (φ c) * g))
  rw [hT]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_invariant_principal_jet_residue
