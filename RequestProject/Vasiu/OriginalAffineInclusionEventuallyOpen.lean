import RequestProject.Vasiu.OriginalPrincipalModelCertificates

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original principal-overlap readbacks produce open immersions
at a finite coefficient stage for the SAME chosen model restriction. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
attribute [local instance] Algebra.TensorProduct.rightAlgebra

 theorem affineInclusion_model_eventually_open
    {K B C : Type u} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K R] [Algebra K B] [Algebra K C]
    [Algebra.FinitePresentation K B] [Algebra.FinitePresentation K C]
    (U V : A.carrier.affineOpens) (hVU : V.1 ≤ U.1)
    {κ : Type v} [Fintype κ] (d : κ → Γ(A.carrier,U.1))
    (hbasic : ∀ i, A.carrier.basicOpen (d i) ≤ V.1)
    (hcoverOriginal : Ideal.span (Set.range (fun i =>
      (A.carrier.presheaf.map (homOfLE hVU).op) (d i))) = ⊤)
    (ψ : B →ₐ[K] C) (b : κ → B)
    (eB : B ⊗[K] R ≃+* Γ(A.carrier,U.1))
    (eC : C ⊗[K] R ≃+* Γ(A.carrier,V.1))
    (hψ : ∀ z, eC (Algebra.TensorProduct.map ψ (AlgHom.id K R) z) =
      (A.carrier.presheaf.map (homOfLE hVU).op)
        (eB z))
    (hb : ∀ i, eB (b i ⊗ₜ[K] (1 : R)) = d i)
    (T : Subalgebra K R) (hT : T.FG) :
    ∃ D : Subalgebra K R, T ≤ D ∧ D.FG ∧
      Ideal.span (Set.range (fun i =>
        Algebra.TensorProduct.map ψ (AlgHom.id K D) (b i ⊗ₜ[K] (1 : D)))) = ⊤ ∧
      (∀ i, Function.Bijective
        (Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id K D)).toRingHom
          (b i ⊗ₜ[K] (1 : D)))) ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map ψ (AlgHom.id K D)).toRingHom)) := by
  let φ := (A.carrier.presheaf.map (homOfLE hVU).op).hom
  have hcover : Ideal.span (Set.range (fun i =>
      Algebra.TensorProduct.map ψ (AlgHom.id K R) (b i ⊗ₜ[K] (1 : R)))) = ⊤ := by
    have hh := finite_unitIdeal_map (fun i => φ (d i)) eC.symm.toRingHom hcoverOriginal
    have hi (i : κ) : Algebra.TensorProduct.map ψ (AlgHom.id K R)
        (b i ⊗ₜ[K] (1 : R)) = eC.symm (φ (d i)) := by
      apply eC.injective
      rw [eC.apply_symm_apply,hψ,hb]
    simpa only [hi] using! hh
  apply finite_canonicalAway_cover_eventually ψ b T hT hcover
  intro i
  apply canonicalAway_bijective_of_equiv_square
    (Algebra.TensorProduct.map ψ (AlgHom.id K R)).toRingHom φ eB eC hψ
    (b i ⊗ₜ[K] (1 : R))
  rw [hb i]
  exact A.affineRestriction_awayMap_bijective U V hVU (d i) (hbasic i)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineInclusion_model_eventually_open
