import RequestProject.Vasiu.AbelianIdentityStalkAugmentation
import RequestProject.Vasiu.PrincipalAugmentationTaylorSeparated

/-! # The original identity stalk embeds by its actual formal Taylor expansion

The original stalk's produced split augmentation and regular uniformizer
instantiate repeated parameter division. The resulting injective ring map
sends the actual uniformizer to X, evaluates every germ to the original
section value in degree zero, and preserves the original structural constants.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- A genuine formal coordinate embedding of the original geometric identity stalk. -/
theorem exists_identity_stalk_taylor_embedding (s : Spec (CommRingCat.of K)) :
    ∃ (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
      (hs : s ∈ V.1),
      let hx : A.one s ∈ U.1 := by
        change s ∈ A.one ⁻¹ᵁ U.1
        rw [hpre]
        exact hs
      ∃ t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)),
        maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t} ∧
        ∃ T : (A.carrier.presheaf.stalk (A.one s)) →+*
            PowerSeries Γ(Spec (CommRingCat.of K), V.1),
          Function.Injective T ∧ T t = PowerSeries.X ∧
          (∀ c : Γ(A.carrier, U.1),
            PowerSeries.coeff 0 (T (A.carrier.presheaf.germ U.1 (A.one s) hx c)) =
              IdentityChart.augmentationRingHom A.one U V hpre c) ∧
          (∀ b : Γ(Spec (CommRingCat.of K), V.1),
            T (A.carrier.presheaf.germ U.1 (A.one s) hx
              (IdentityChart.structureMap A.hom U V hUV b)) = PowerSeries.C b) := by
  obtain ⟨V, U, hUV, hpre, hs, τ, hg, hb, hker⟩ :=
    A.exists_identity_stalk_split_augmentation s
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
  let ρ : Γ(Spec (CommRingCat.of K), V.1) →+*
      (A.carrier.presheaf.stalk (A.one s)) :=
    (A.carrier.presheaf.germ U.1 (A.one s) hx).hom.comp
      (IdentityChart.structureMap A.hom U V hUV)
  letI := ρ.toAlgebra
  let σ : (A.carrier.presheaf.stalk (A.one s)) →ₐ[Γ(Spec (CommRingCat.of K), V.1)]
      Γ(Spec (CommRingCat.of K), V.1) :=
    { τ with commutes' := hb }
  letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨t, ht, hmax⟩ := A.exists_identity_stalk_regular_uniformizer s
  have hI : RingHom.ker σ.toRingHom = Ideal.span {t} := hker.trans hmax
  let T := principalAugmentationTaylor σ ht hI
  refine ⟨t, ht, hmax, T.toRingHom,
    principalAugmentationTaylor_injective σ ht hI,
    principalAugmentationTaylor_parameter σ ht hI, ?_, ?_⟩
  · intro c
    change PowerSeries.coeff 0 (principalAugmentationTaylor σ ht hI
      (A.carrier.presheaf.germ U.1 (A.one s) hx c)) = _
    rw [principalAugmentationTaylor_coeff]
    exact hg c
  · intro b
    change T (algebraMap Γ(Spec (CommRingCat.of K), V.1)
      (A.carrier.presheaf.stalk (A.one s)) b) = PowerSeries.C b
    rw [T.commutes, PowerSeries.algebraMap_eq]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_stalk_taylor_embedding
