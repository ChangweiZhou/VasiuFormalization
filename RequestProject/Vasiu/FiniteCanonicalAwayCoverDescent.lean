import RequestProject.Vasiu.FiniteFamilyMapEventuallyBijective
import RequestProject.Vasiu.FinitePrincipalCoverCoefficientDescent
import RequestProject.Vasiu.CanonicalAwayBaseChangeBijectivity
import RequestProject.Vasiu.CanonicalAwayBijectiveLocalization

/-! A single coefficient stage retains the SAME finite canonical localization
maps and the literal image-cover certificate, hence its Spec map is open. -/
noncomputable section
universe u v
open scoped TensorProduct BigOperators
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

 theorem finite_unitIdeal_map
    {P Q : Type*} [CommRing P] [CommRing Q] {ι : Type*} [Fintype ι]
    (f : ι → P) (φ : P →+* Q) (h : Ideal.span (Set.range f) = ⊤) :
    Ideal.span (Set.range (fun i => φ (f i))) = ⊤ := by
  classical
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1 : P) ∈ Ideal.span (Set.range f) by rw [h]; trivial)
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  refine ⟨fun i => φ (c i), ?_⟩
  simpa only [map_sum,map_mul,map_one] using! congrArg φ hc

variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
variable [Algebra R S] [Algebra R B] [Algebra R C]

 theorem fixed_tensor_unitIdeal_eventually
    {ι : Type v} [Fintype ι] (c : ι → C) (A : Subalgebra R S) (hA : A.FG)
    (hc : Ideal.span (Set.range (fun i => (1 : S) ⊗ₜ[R] c i)) = ⊤) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      Ideal.span (Set.range (fun i => (1 : D) ⊗ₜ[R] c i)) = ⊤ := by
  have hh : Ideal.span (Set.range (fun i =>
      tensorCoefficientMap A ((1 : A) ⊗ₜ[R] c i))) = ⊤ := by
    simpa only [tensorCoefficientMap, Algebra.TensorProduct.map_tmul, map_one,
      AlgHom.id_apply] using hc
  obtain ⟨D,hAD,hD,hcov⟩ := finite_principal_cover_coefficients_descend
    A hA (fun i => (1 : A) ⊗ₜ[R] c i) hh
  refine ⟨D,hAD,hD,?_⟩
  simpa only [Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply] using! hcov

 theorem fixed_tensor_unitIdeal_mono
    {ι : Type v} [Fintype ι] (c : ι → C) {A D : Subalgebra R S} (hAD : A ≤ D)
    (hc : Ideal.span (Set.range (fun i => (1 : A) ⊗ₜ[R] c i)) = ⊤) :
    Ideal.span (Set.range (fun i => (1 : D) ⊗ₜ[R] c i)) = ⊤ := by
  have hh := finite_unitIdeal_map (fun i => (1 : A) ⊗ₜ[R] c i)
    (Algebra.TensorProduct.map (Subalgebra.inclusion hAD) (AlgHom.id R C)).toRingHom hc
  change Ideal.span (Set.range (fun i => Algebra.TensorProduct.map
    (Subalgebra.inclusion hAD) (AlgHom.id R C) ((1 : A) ⊗ₜ[R] c i))) = ⊤ at hh
  simpa only [Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply] using! hh

attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable [Algebra.FinitePresentation R B] [Algebra.FinitePresentation R C]

-- Mathlib v4.34: elaborating the tensor-product cover needs more unfolding.
set_option maxHeartbeats 1000000 in
theorem finite_canonicalAway_cover_eventually
    {ι : Type v} [Fintype ι] (ψ : B →ₐ[R] C) (b : ι → B)
    (A : Subalgebra R S) (hA : A.FG)
    (hcover : Ideal.span (Set.range (fun i =>
      Algebra.TensorProduct.map ψ (AlgHom.id R S) (b i ⊗ₜ[R] (1 : S)))) = ⊤)
    (hbij : ∀ i, Function.Bijective
      (Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R S)).toRingHom
        (b i ⊗ₜ[R] (1 : S)))) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      Ideal.span (Set.range (fun i =>
        Algebra.TensorProduct.map ψ (AlgHom.id R D) (b i ⊗ₜ[R] (1 : D)))) = ⊤ ∧
      (∀ i, Function.Bijective
        (Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R D)).toRingHom
          (b i ⊗ₜ[R] (1 : D)))) ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map ψ (AlgHom.id R D)).toRingHom)) := by
  have hleft : Ideal.span (Set.range (fun i => (1 : S) ⊗ₜ[R] ψ (b i))) = ⊤ := by
    have hh := finite_unitIdeal_map _ (Algebra.TensorProduct.comm R C S).toRingHom hcover
    change Ideal.span (Set.range (fun i => Algebra.TensorProduct.comm R C S
      (Algebra.TensorProduct.map ψ (AlgHom.id R S) (b i ⊗ₜ[R] (1 : S))))) = ⊤ at hh
    simpa only [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      Algebra.TensorProduct.comm_tmul] using hh
  obtain ⟨E,hAE,hE,hcoverE⟩ := fixed_tensor_unitIdeal_eventually (fun i => ψ (b i)) A hA hleft
  have hf (i : ι) : Function.Bijective
      (Algebra.TensorProduct.map (AlgHom.id S S) (Localization.awayMapₐ ψ (b i))) := by
    change Function.Bijective
      (Algebra.TensorProduct.map (AlgHom.id R S) (Localization.awayMapₐ ψ (b i)))
    exact (canonicalAwayMap_baseChange_bijective_iff (S := S) ψ (b i)).mpr (hbij i)
  obtain ⟨D,hED,hD,hfD⟩ := finite_family_maps_eventually_bijective
    (fun i => Localization.Away (b i)) (fun i => Localization.Away (ψ (b i)))
    (fun i => Localization.awayMapₐ ψ (b i)) E hE hf
  have hcoverDleft := fixed_tensor_unitIdeal_mono (fun i => ψ (b i)) hED hcoverE
  have hcoverD : Ideal.span (Set.range (fun i =>
      Algebra.TensorProduct.map ψ (AlgHom.id R D) (b i ⊗ₜ[R] (1 : D)))) = ⊤ := by
    have hh := finite_unitIdeal_map _ (Algebra.TensorProduct.comm R D C).toRingHom hcoverDleft
    change Ideal.span (Set.range (fun i => Algebra.TensorProduct.comm R D C
      ((1 : D) ⊗ₜ[R] ψ (b i)))) = ⊤ at hh
    simpa only [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      Algebra.TensorProduct.comm_tmul] using hh
  have hbijD (i : ι) : Function.Bijective
      (Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R D)).toRingHom
        (b i ⊗ₜ[R] (1 : D))) :=
    (canonicalAwayMap_baseChange_bijective_iff (S := D) ψ (b i)).mp (hfD i)
  exact ⟨D,hAE.trans hED,hD,hcoverD,hbijD,
    spec_isOpenImmersion_of_canonicalAwayMap_bijective
      (Algebra.TensorProduct.map ψ (AlgHom.id R D)).toRingHom
      (fun i => b i ⊗ₜ[R] (1 : D)) hcoverD hbijD⟩

end VasiuICM
#print axioms VasiuICM.finite_unitIdeal_map
#print axioms VasiuICM.fixed_tensor_unitIdeal_eventually
#print axioms VasiuICM.fixed_tensor_unitIdeal_mono
#print axioms VasiuICM.finite_canonicalAway_cover_eventually
