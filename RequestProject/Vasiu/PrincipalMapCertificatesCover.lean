import RequestProject.Vasiu.OriginalPrincipalInclusionModelStage

/-! Exact principal images and a literal source unit ideal, together,
prove the piece images cover the source spectrum. Openness alone is not used. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

theorem principalMapCertificates_cover
    {B : Type u} [CommRing B] {ι : Type v}
    (C : ι → Type u) [∀ i, CommRing (C i)]
    (φ : ∀ i, B →+* C i) (b : ι → B)
    (hc : Ideal.span (Set.range b) = ⊤)
    (hp : ∀ i, PrincipalMapCertificate (φ i) (b i)) :
    ∀ x : PrimeSpectrum B, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (φ i)) := by
  have ht : (⨆ i, PrimeSpectrum.basicOpen (b i)) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hc
  intro x
  have hx : x ∈ (⨆ i, PrimeSpectrum.basicOpen (b i)) := by rw [ht]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  refine ⟨i,?_⟩
  rw [(hp i).2.2.2]
  exact hi

end VasiuICM
#print axioms VasiuICM.principalMapCertificates_cover
