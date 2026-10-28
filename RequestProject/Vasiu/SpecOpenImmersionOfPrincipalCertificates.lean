import RequestProject.Vasiu.OpenImmersionFromPreimageLocalizations

/-! Finite principal localization certificates force the SAME affine map to
be an open immersion. Full-preimage compatibility is derived from φ(b_i),
not supplied as a topological injectivity assumption. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

theorem spec_isOpenImmersion_of_principal_certificates
    {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C)
    {ι : Type v} (b : ι → B)
    (hcover : Ideal.span (Set.range (fun i => φ (b i))) = ⊤)
    (hlocal : ∀ i,
      letI := ((algebraMap C (Localization.Away (φ (b i)))).comp φ).toAlgebra
      IsLocalization.Away (b i) (Localization.Away (φ (b i)))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) := by
  let Z (i : ι) := Spec (.of (Localization.Away (φ (b i))))
  let j (i : ι) : Z i ⟶ Spec (.of C) :=
    Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away (φ (b i)))))
  let V (i : ι) : (Spec (.of B)).Opens := PrimeSpectrum.basicOpen (b i)
  have hj (i : ι) : IsOpenImmersion (j i) := by dsimp [j,Z]; infer_instance
  letI := hj
  apply isOpenImmersion_of_preimage_cover (Spec.map (CommRingCat.ofHom φ)) Z j V
  · intro x
    have hc : (⨆ i, PrimeSpectrum.basicOpen (φ (b i))) = ⊤ :=
      PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hcover
    have hx : x ∈ (⨆ i, PrimeSpectrum.basicOpen (φ (b i))) := by rw [hc]; trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    refine ⟨i,?_⟩
    change x ∈ Set.range (PrimeSpectrum.comap
      (algebraMap C (Localization.Away (φ (b i)))))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (φ (b i))) (φ (b i))]
    exact hi
  · intro i
    apply Opens.ext
    change Set.range (PrimeSpectrum.comap
        (algebraMap C (Localization.Away (φ (b i))))) =
      (PrimeSpectrum.comap φ) ⁻¹' (PrimeSpectrum.basicOpen (b i) : Set (PrimeSpectrum B))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (φ (b i))) (φ (b i))]
    rfl
  · intro i
    exact spec_localized_composite_isOpenImmersion φ (b i) (hlocal i)

end VasiuICM
#print axioms VasiuICM.spec_isOpenImmersion_of_principal_certificates
