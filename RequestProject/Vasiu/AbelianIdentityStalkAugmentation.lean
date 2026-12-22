import RequestProject.Vasiu.LocalizedSplitAugmentation
import RequestProject.Vasiu.AbelianIdentityStalkDVR

/-! # The original identity stalk has its actual split augmentation

The original section's affine augmentation extends to the actual identity
stalk. Its value on every original germ is the section value, it splits the
original structural coefficients, and its kernel is the actual maximal ideal.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The genuine stalk map extends the actual affine section evaluation and splits constants. -/
theorem exists_identity_stalk_split_augmentation (s : Spec (CommRingCat.of K)) :
    ∃ (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
      (hs : s ∈ V.1),
      let hx : A.one s ∈ U.1 := by
        change s ∈ A.one ⁻¹ᵁ U.1
        rw [hpre]
        exact hs
      ∃ τ : (A.carrier.presheaf.stalk (A.one s)) →+* Γ(Spec (CommRingCat.of K), V.1),
        (∀ c : Γ(A.carrier, U.1),
          τ (A.carrier.presheaf.germ U.1 (A.one s) hx c) =
            IdentityChart.augmentationRingHom A.one U V hpre c) ∧
        (∀ b : Γ(Spec (CommRingCat.of K), V.1),
          τ (A.carrier.presheaf.germ U.1 (A.one s) hx
            (IdentityChart.structureMap A.hom U V hUV b)) = b) ∧
        RingHom.ker τ = maximalIdeal (A.carrier.presheaf.stalk (A.one s)) := by
  obtain ⟨V, U, hs, hUV, hpre, t, ht, hI, hprime, hdomain, hdvr⟩ :=
    A.exists_identity_chart_discrete_valuation_ring s
  refine ⟨V, U, hUV, hpre, hs, ?_⟩
  have hx : A.one s ∈ U.1 := by
    change s ∈ A.one ⁻¹ᵁ U.1
    rw [hpre]
    exact hs
  have hVtop : V.1 = ⊤ := by
    apply top_unique
    intro x hx'
    simpa only [Subsingleton.elim x s] using! hs
  have hfield : IsField Γ(Spec (CommRingCat.of K), V.1) := by
    rw [hVtop]
    exact isField_of_isIntegral_of_subsingleton (Spec (CommRingCat.of K))
  letI := hfield.toField
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s, hx⟩
  letI : Algebra Γ(Spec (CommRingCat.of K), V.1)
      (A.carrier.presheaf.stalk (A.one s)) :=
    ((algebraMap Γ(A.carrier, U.1) (A.carrier.presheaf.stalk (A.one s))).comp
      (algebraMap Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1))).toAlgebra
  letI : IsScalarTower Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
      (A.carrier.presheaf.stalk (A.one s)) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hker : RingHom.ker σ.toRingHom = A.one.ker.ideal U :=
    IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre
  letI : (RingHom.ker σ.toRingHom).IsPrime := RingHom.ker_isPrime σ.toRingHom
  letI : IsLocalization.AtPrime (A.carrier.presheaf.stalk (A.one s))
      (RingHom.ker σ.toRingHom) := by
    have hp : RingHom.ker σ.toRingHom =
        (U.2.primeIdealOf ⟨A.one s, hx⟩).asIdeal :=
      hker.trans (IdentityChart.sectionIdeal_eq_primeIdealOf A.one U V hpre s hs)
    have hm : (RingHom.ker σ.toRingHom).primeCompl =
        (U.2.primeIdealOf ⟨A.one s, hx⟩).asIdeal.primeCompl := by
      ext c
      change c ∉ RingHom.ker σ.toRingHom ↔
        c ∉ (U.2.primeIdealOf ⟨A.one s, hx⟩).asIdeal
      rw [hp]
    change IsLocalization (RingHom.ker σ.toRingHom).primeCompl
      (A.carrier.presheaf.stalk (A.one s))
    rw [hm]
    exact U.2.isLocalization_stalk ⟨A.one s, hx⟩
  let τ := localizedSplitAugmentation σ (A.carrier.presheaf.stalk (A.one s))
  have hg (c : Γ(A.carrier, U.1)) :
      τ (A.carrier.presheaf.germ U.1 (A.one s) hx c) =
        IdentityChart.augmentationRingHom A.one U V hpre c :=
    localizedSplitAugmentation_algebraMap σ _ c
  refine ⟨τ.toRingHom, hg, ?_, localizedSplitAugmentation_ker σ _⟩
  intro b
  exact (hg (IdentityChart.structureMap A.hom U V hUV b)).trans
    (IdentityChart.augmentationRingHom_structureMap A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre b)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_stalk_split_augmentation
