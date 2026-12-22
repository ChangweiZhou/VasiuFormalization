import RequestProject.Vasiu.OriginalPrincipalModelCertificates

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original principal-overlap readbacks produce open immersions
at a finite coefficient stage for the SAME chosen model restriction. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
attribute [local instance] Algebra.TensorProduct.rightAlgebra

 theorem originalRestriction_model_eventually_open
    {K B C : Type u} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K R] [Algebra K B] [Algebra K C]
    [Algebra.FinitePresentation K B] [Algebra.FinitePresentation K C]
    (U V : A.carrier.affineOpens) (hUV : IsAffineOpen (U.1 ⊓ V.1))
    (P : AffinePrincipalOverlapData U V)
    (ψ : B →ₐ[K] C) (b : P.points → B)
    (eB : B ⊗[K] R ≃+* Γ(A.carrier,U.1))
    (eC : C ⊗[K] R ≃+* Γ(A.carrier,U.1 ⊓ V.1))
    (hψ : ∀ z, eC (Algebra.TensorProduct.map ψ (AlgHom.id K R) z) =
      (A.carrier.presheaf.map (homOfLE (show U.1 ⊓ V.1 ≤ U.1 from inf_le_left)).op)
        (eB z))
    (hb : ∀ i, eB (b i ⊗ₜ[K] (1 : R)) = P.left i)
    (T : Subalgebra K R) (hT : T.FG) :
    ∃ D : Subalgebra K R, T ≤ D ∧ D.FG ∧
      Ideal.span (Set.range (fun i =>
        Algebra.TensorProduct.map ψ (AlgHom.id K D) (b i ⊗ₜ[K] (1 : D)))) = ⊤ ∧
      (∀ i, Function.Bijective
        (Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id K D)).toRingHom
          (b i ⊗ₜ[K] (1 : D)))) ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map ψ (AlgHom.id K D)).toRingHom)) := by
  have hd (i : P.points) : eB.symm (P.left i) = b i ⊗ₜ[K] (1 : R) := by
    apply eB.injective
    rw [eB.apply_symm_apply,hb i]
  obtain ⟨hcover,hbij⟩ := A.principalOverlap_model_certificates U V hUV P
    (Algebra.TensorProduct.map ψ (AlgHom.id K R)).toRingHom eB eC hψ
  simp_rw [hd] at hcover
  apply finite_canonicalAway_cover_eventually ψ b T hT hcover
  intro i
  rw [← hd i]
  exact hbij i

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalRestriction_model_eventually_open
