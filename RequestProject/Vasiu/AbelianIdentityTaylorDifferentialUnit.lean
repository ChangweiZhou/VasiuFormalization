import RequestProject.Vasiu.AbelianIdentityStalkAugmentation
import RequestProject.Vasiu.AbelianIdentityStalkDifferentialFrame
import RequestProject.Vasiu.PrincipalAugmentationTaylorDifferential

/-! # The actual original invariant differential has a unit Taylor factor

The original geometric split augmentation, regular uniformizer, and produced
global invariant frame are used together on the same original chart. The
formal derivative of the actual Taylor expansion evaluates that literal
invariant differential to a power-series unit, in every characteristic.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- A unit formal differential factor is produced for the original global frame. -/
theorem exists_identity_taylor_invariant_differential_unit
    (s : Spec (CommRingCat.of K)) :
    ∃ (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
      (hs : s ∈ V.1),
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
      ∃ σ : (A.carrier.presheaf.stalk (A.one s)) →ₐ[Γ(Spec (CommRingCat.of K), V.1)]
          Γ(Spec (CommRingCat.of K), V.1),
        (∀ c : Γ(A.carrier, U.1),
          σ (A.carrier.presheaf.germ U.1 (A.one s) hx c) =
            IdentityChart.augmentationRingHom A.one U V hpre c) ∧
        RingHom.ker σ.toRingHom = maximalIdeal (A.carrier.presheaf.stalk (A.one s)) ∧
        ∃ (t : A.carrier.presheaf.stalk (A.one s))
          (ht : t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)))
          (hI : RingHom.ker σ.toRingHom = Ideal.span {t}),
          letI : Algebra (A.carrier.presheaf.stalk (A.one s))
              (PowerSeries Γ(Spec (CommRingCat.of K), V.1)) :=
            (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
          ∃ ω : Γ(A.hom.kaehler, ⊤), Scheme.Modules.IsFrameOn ω ⊤ ∧
            IsUnit (principalAugmentationTaylorDifferential σ ht hI
              (KaehlerDifferential.map Γ(Spec (CommRingCat.of K), V.1)
                Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
                (A.carrier.presheaf.stalk (A.one s))
                ((IdentityChart.differentialSectionsEquiv A.hom U V hUV).symm
                  (A.hom.kaehler.presheaf.map
                    (homOfLE (show U.1 ≤ ⊤ from le_top)).op ω)))) := by
  obtain ⟨V, U, hUV, hpre, hs, τ, hg, hb, hker⟩ :=
    A.exists_identity_stalk_split_augmentation s
  refine ⟨V, U, hUV, hpre, hs, ?_⟩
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
  let σ : (A.carrier.presheaf.stalk (A.one s)) →ₐ[Γ(Spec (CommRingCat.of K), V.1)]
      Γ(Spec (CommRingCat.of K), V.1) := { τ with commutes' := hb }
  obtain ⟨t, ht, hmax⟩ := A.exists_identity_stalk_regular_uniformizer s
  have hI : RingHom.ker σ.toRingHom = Ideal.span {t} := hker.trans hmax
  refine ⟨σ, hg, hker, t, ht, hI, ?_⟩
  letI : Algebra (A.carrier.presheaf.stalk (A.one s))
      (PowerSeries Γ(Spec (CommRingCat.of K), V.1)) :=
    (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
  obtain ⟨ω, hω, Φ, hΦ⟩ := A.exists_identity_stalk_differential_frame_on_chart s V U hUV hx
  refine ⟨ω, hω, ?_⟩
  rw [← hΦ]
  exact principalAugmentationTaylorDifferential_frame_isUnit σ ht hI Φ

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_taylor_invariant_differential_unit
