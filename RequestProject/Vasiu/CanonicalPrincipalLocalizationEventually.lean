import RequestProject.Vasiu.CanonicalAwayPrincipalImage
import RequestProject.Vasiu.CanonicalAwayEventuallyBijective
import RequestProject.Vasiu.FiniteCanonicalAwayCoverDescent

/-! The SAME principal-piece map becomes an actual localization at a finite
coefficient stage, retaining its exact principal-open image. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra R B] [Algebra R C]

 theorem fixed_tensor_unit_eventually
    (c : C) (A : Subalgebra R S) (hA : A.FG)
    (hu : IsUnit ((1 : S) ⊗ₜ[R] c)) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧ IsUnit ((1 : D) ⊗ₜ[R] c) := by
  have hc : Ideal.span (Set.range (fun _ : Unit => (1 : S) ⊗ₜ[R] c)) = ⊤ := by
    simpa only [Set.range_const,Ideal.span_singleton_eq_top] using! hu
  obtain ⟨D,hAD,hD,hcov⟩ := fixed_tensor_unitIdeal_eventually (fun _ : Unit => c) A hA hc
  refine ⟨D,hAD,hD,?_⟩
  simpa only [Set.range_const,Ideal.span_singleton_eq_top] using! hcov

 theorem fixed_tensor_unit_mono
    (c : C) {A D : Subalgebra R S} (hAD : A ≤ D)
    (hu : IsUnit ((1 : A) ⊗ₜ[R] c)) : IsUnit ((1 : D) ⊗ₜ[R] c) := by
  have hh := hu.map (Algebra.TensorProduct.map (Subalgebra.inclusion hAD) (AlgHom.id R C))
  simpa only [Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply] using! hh

attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable [Algebra.FinitePresentation R B] [Algebra.FinitePresentation R C]

 theorem canonical_principal_localization_eventually
    (ψ : B →ₐ[R] C) (b : B) (A : Subalgebra R S) (hA : A.FG)
    (hu : IsUnit (Algebra.TensorProduct.map ψ (AlgHom.id R S) (b ⊗ₜ[R] (1 : S))))
    (hbij : Function.Bijective (Localization.awayMap
      (Algebra.TensorProduct.map ψ (AlgHom.id R S)).toRingHom (b ⊗ₜ[R] (1 : S)))) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      IsUnit (Algebra.TensorProduct.map ψ (AlgHom.id R D) (b ⊗ₜ[R] (1 : D))) ∧
      (letI := (Algebra.TensorProduct.map ψ (AlgHom.id R D)).toRingHom.toAlgebra
       IsLocalization.Away (b ⊗ₜ[R] (1 : D)) (C ⊗[R] D)) ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map ψ (AlgHom.id R D)).toRingHom)) ∧
      Set.range (PrimeSpectrum.comap
        (Algebra.TensorProduct.map ψ (AlgHom.id R D)).toRingHom) =
        (PrimeSpectrum.basicOpen (b ⊗ₜ[R] (1 : D)) : Set (PrimeSpectrum (B ⊗[R] D))) := by
  have huLeft : IsUnit ((1 : S) ⊗ₜ[R] ψ b) := by
    have hh := hu.map (Algebra.TensorProduct.comm R C S).toRingHom
    change IsUnit (Algebra.TensorProduct.comm R C S
      (Algebra.TensorProduct.map ψ (AlgHom.id R S) (b ⊗ₜ[R] (1 : S)))) at hh
    simpa only [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      Algebra.TensorProduct.comm_tmul] using hh
  obtain ⟨E,hAE,hE,huE⟩ := fixed_tensor_unit_eventually (ψ b) A hA huLeft
  obtain ⟨D,hED,hD,hbijD⟩ := canonicalAwayMap_eventually_bijective ψ b E hE hbij
  have huDleft := fixed_tensor_unit_mono (ψ b) hED huE
  have huD : IsUnit (Algebra.TensorProduct.map ψ (AlgHom.id R D) (b ⊗ₜ[R] (1 : D))) := by
    have hh := huDleft.map (Algebra.TensorProduct.comm R D C).toRingHom
    change IsUnit (Algebra.TensorProduct.comm R D C ((1 : D) ⊗ₜ[R] ψ b)) at hh
    simpa only [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      Algebra.TensorProduct.comm_tmul] using hh
  obtain ⟨hopen,hrange⟩ := spec_principal_image_of_unit_canonicalAway_bijective
    (Algebra.TensorProduct.map ψ (AlgHom.id R D)).toRingHom (b ⊗ₜ[R] (1 : D)) huD hbijD
  exact ⟨D,hAE.trans hED,hD,huD,
    isLocalization_of_unit_image_canonicalAway_bijective
      (Algebra.TensorProduct.map ψ (AlgHom.id R D)).toRingHom (b ⊗ₜ[R] (1 : D)) huD hbijD,
    hopen,hrange⟩

end VasiuICM
#print axioms VasiuICM.fixed_tensor_unit_eventually
#print axioms VasiuICM.fixed_tensor_unit_mono
#print axioms VasiuICM.canonical_principal_localization_eventually
