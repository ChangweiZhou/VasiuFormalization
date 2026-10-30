import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Ideal.Span
import RequestProject.Verified.FlatCoverDescent

/-! A finite actual standard-étale principal-open cover, extracted from native
local structure and affine quasi-compactness expressed by finite ideal span. -/
noncomputable section
namespace VasiuICM.EtaleDeformation
universe u
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
variable [Algebra.Etale R A]

theorem exists_finite_standardEtale_cover :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧
      ∀ x : s, Algebra.IsStandardEtale R (Localization.Away (x : A)) := by
  classical
  have hloc (p : PrimeSpectrum A) :
      ∃ f : A, f ∉ p.asIdeal ∧ Algebra.IsStandardEtale R (Localization.Away f) :=
    Algebra.IsEtaleAt.exists_isStandardEtale (R := R) p.asIdeal
  choose f hf hstd using hloc
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    by_contra h
    obtain ⟨m,hm,hsub⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range f)) h
    let p : PrimeSpectrum A := ⟨m,hm.isPrime⟩
    exact hf p (hsub (Ideal.subset_span ⟨p,rfl⟩))
  obtain ⟨s,hs,hspan⟩ := (Ideal.span_eq_top_iff_finite (Set.range f)).mp hspan
  refine ⟨s,hspan,?_⟩
  intro x
  obtain ⟨p,hp⟩ := hs x.property
  have hpx : f p = (x : A) := hp
  rw [← hpx]
  exact hstd p

theorem exists_finite_standardEtale_faithful_cover [Module.FaithfullyFlat R A] :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧
      (∀ x : s, Algebra.IsStandardEtale R (Localization.Away (x : A))) ∧
      Module.FaithfullyFlat R (∀ x : s, Localization.Away (x : A)) := by
  classical
  obtain ⟨s,hs,hstd⟩ := exists_finite_standardEtale_cover R A
  have hrange : Set.range (fun x : s => (x : A)) = (s : Set A) := by
    ext x
    simp
  letI : Module.FaithfullyFlat A (∀ x : s, Localization.Away (x : A)) :=
    VasiuICM.Module.FaithfullyFlat.pi_localizationAway_of_span_eq_top
      (fun x : s => (x : A)) (by rw [hrange]; exact hs)
  refine ⟨s,hs,hstd,?_⟩
  exact Module.FaithfullyFlat.trans R A (∀ x : s, Localization.Away (x : A))

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.exists_finite_standardEtale_cover
#print axioms VasiuICM.EtaleDeformation.exists_finite_standardEtale_faithful_cover
