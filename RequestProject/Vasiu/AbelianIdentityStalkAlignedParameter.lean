import RequestProject.Vasiu.LocalizedSplitAugmentation
import RequestProject.Vasiu.AbelianIdentityLocalDVR
import RequestProject.Vasiu.FieldSectionPointPrime

/-! # One original affine equation and its actual stalk augmentation

The fixed-chart lemma never chooses a second chart.
The existential wrapper invokes the original chart producer exactly once.
The coefficient ring remains the sections of that original base chart.
-/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- Extend the original augmentation on a supplied regular identity chart.
The resulting regular stalk parameter is literally the germ of its equation. -/
theorem exists_identity_stalk_split_augmentation_on_regular_chart
    (s : Spec (CommRingCat.of K))
    (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (hs : s ∈ V.1) (t : Γ(A.carrier, U.1))
    (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) :
    let hx : A.one s ∈ U.1 := by
      change s ∈ A.one ⁻¹ᵁ U.1
      rw [hpre]
      exact hs
    ∃ τ : (A.carrier.presheaf.stalk (A.one s)) →+*
        Γ(Spec (CommRingCat.of K), V.1),
      (∀ c : Γ(A.carrier, U.1),
        τ (A.carrier.presheaf.germ U.1 (A.one s) hx c) =
          IdentityChart.augmentationRingHom A.one U V hpre c) ∧
      (∀ b : Γ(Spec (CommRingCat.of K), V.1),
        τ (A.carrier.presheaf.germ U.1 (A.one s) hx
          (IdentityChart.structureMap A.hom U V hUV b)) = b) ∧
      A.carrier.presheaf.germ U.1 (A.one s) hx t ∈
        nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) ∧
      RingHom.ker τ = maximalIdeal (A.carrier.presheaf.stalk (A.one s)) ∧
      maximalIdeal (A.carrier.presheaf.stalk (A.one s)) =
        Ideal.span {A.carrier.presheaf.germ U.1 (A.one s) hx t} := by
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
    ((A.carrier.presheaf.germ U.1 (A.one s) hx).hom.comp
      (IdentityChart.structureMap A.hom U V hUV)).toAlgebra
  letI : IsScalarTower Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
      (A.carrier.presheaf.stalk (A.one s)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
  refine ⟨τ.toRingHom, hg, ?_, ?_, localizedSplitAugmentation_ker σ _, ?_⟩
  · intro b
    exact (hg (IdentityChart.structureMap A.hom U V hUV b)).trans
      (IdentityChart.augmentationRingHom_structureMap A.hom A.one
        A.toCommGroupSchemeOver.one_hom U V hUV hpre b)
  · exact IsLocalization.nonZeroDivisors_le_comap
      (RingHom.ker σ.toRingHom).primeCompl _ ht
  · let f := (A.carrier.presheaf.germ U.1 (A.one s) hx).hom
    calc
      maximalIdeal (A.carrier.presheaf.stalk (A.one s)) =
          (RingHom.ker σ.toRingHom).map f :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker σ.toRingHom) _).symm
      _ = (Ideal.span {t}).map f := congrArg (fun I => I.map f) (hker.trans hI)
      _ = Ideal.span {f t} := by rw [Ideal.map_span, Set.image_singleton]

/-- Retain the chart, its regular equation, and every actual stalk comparison
from one invocation of the existing original identity-chart producer. -/
theorem exists_identity_stalk_aligned_regular_augmentation
    (s : Spec (CommRingCat.of K)) :
    ∃ (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
      (hs : s ∈ V.1) (t : Γ(A.carrier, U.1)),
      t ∈ nonZeroDivisors Γ(A.carrier, U.1) ∧
      A.one.ker.ideal U = Ideal.span {t} ∧
      let hx : A.one s ∈ U.1 := by
        change s ∈ A.one ⁻¹ᵁ U.1
        rw [hpre]
        exact hs
      ∃ τ : (A.carrier.presheaf.stalk (A.one s)) →+*
          Γ(Spec (CommRingCat.of K), V.1),
        (∀ c : Γ(A.carrier, U.1),
          τ (A.carrier.presheaf.germ U.1 (A.one s) hx c) =
            IdentityChart.augmentationRingHom A.one U V hpre c) ∧
        (∀ b : Γ(Spec (CommRingCat.of K), V.1),
          τ (A.carrier.presheaf.germ U.1 (A.one s) hx
            (IdentityChart.structureMap A.hom U V hUV b)) = b) ∧
        A.carrier.presheaf.germ U.1 (A.one s) hx t ∈
          nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) ∧
        RingHom.ker τ = maximalIdeal (A.carrier.presheaf.stalk (A.one s)) ∧
        maximalIdeal (A.carrier.presheaf.stalk (A.one s)) =
          Ideal.span {A.carrier.presheaf.germ U.1 (A.one s) hx t} := by
  obtain ⟨V, U, hs, hUV, hpre, t, ht, hI, hprime, hdomain, hdvr⟩ :=
    A.exists_identity_chart_discrete_valuation_ring s
  exact ⟨V, U, hUV, hpre, hs, t, ht, hI,
    A.exists_identity_stalk_split_augmentation_on_regular_chart
      s V U hUV hpre hs t ht hI⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_stalk_split_augmentation_on_regular_chart
#print axioms VasiuICM.AbelianSchemeCore.exists_identity_stalk_aligned_regular_augmentation
