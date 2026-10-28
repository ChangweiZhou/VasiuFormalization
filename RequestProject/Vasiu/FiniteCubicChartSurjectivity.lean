import RequestProject.Vasiu.FiniteAlgebraQuotientNakayama
import RequestProject.Vasiu.FilteredCubicTargetCoverAlgebra
import Mathlib.RingTheory.RingHom.Surjective

/-! Finite chart-two map: the actual cubic equation, surjective reduction
at the identity ideal, and surjectivity on the chart-zero overlap force
surjectivity of the original ring map. No source/target immersion is assumed. -/
noncomputable section
universe u v
namespace VasiuICM

/-- Convert the genuine two-principal-open cover to the native ring span
hypothesis, not merely a cover of a distinguished subset. -/
theorem span_pair_eq_top_of_basicOpen_cover
    {R : Type u} [CommRing R] (v r : R)
    (h : PrimeSpectrum.basicOpen v ⊔ PrimeSpectrum.basicOpen r = ⊤) :
    Ideal.span ({v,r} : Set R) = ⊤ := by
  apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
  convert h using 1 <;> ext p <;> simp

/-- Native source-local surjectivity on the two actual principal opens. -/
theorem ringHom_surjective_of_two_basicOpen_cover
    {R B : Type u} [CommRing R] [CommRing B]
    (f : R →+* B) (v r : R)
    (hcover : PrimeSpectrum.basicOpen v ⊔ PrimeSpectrum.basicOpen r = ⊤)
    (hv : Function.Surjective (Localization.awayMap f v))
    (hr : Function.Surjective (Localization.awayMap f r)) :
    Function.Surjective f := by
  apply RingHom.surjective_ofLocalizationSpan f ({v,r} : Set R)
    (span_pair_eq_top_of_basicOpen_cover v r hcover)
  intro a
  rcases Set.mem_insert_iff.mp a.property with ha | ha
  · rw [ha]
    exact hv
  · have ha' : (a : R) = r := Set.mem_singleton_iff.mp ha
    rw [ha']
    exact hr

/-- Actual finite-algebra chart-two receiver. The equation is in the
TARGET chart ring R; J=(u,v) pulls back to the original identity ideal I.
Only the chart-zero overlap localization is supplied as surjective. The
second localization and their whole-spectrum cover are both produced. -/
theorem finiteCubicChart_algebraMap_surjective
    {S : Type v} {R B : Type u}
    [CommRing S] [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B]
    (ρ : S →+* R) (θ : S →+* B)
    (hcomm : (algebraMap R B).comp ρ = θ)
    (a1 a2 a3 a4 a6 : S) (u v : R)
    (hz : MvPolynomial.eval₂Hom ρ ![v,u,1]
      (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0)
    (I : Ideal B)
    (hI : (Ideal.span ({u,v} : Set R)).map (algebraMap R B) = I)
    (hs : Function.Surjective ((Ideal.Quotient.mk I).comp θ))
    (hv : Function.Surjective (Localization.awayMap (algebraMap R B) v)) :
    Function.Surjective (algebraMap R B) := by
  obtain ⟨r,hr,hsr⟩ :=
    exists_sub_one_mem_and_away_surjective_of_base_quotient_surjective
      ρ θ hcomm (Ideal.span ({u,v} : Set R)) I hI hs
  exact ringHom_surjective_of_two_basicOpen_cover (algebraMap R B) v r
    (filteredCubic_chartTwo_basicOpen_cover ρ a1 a2 a3 a4 a6 u v r hz hr)
    hv hsr

end VasiuICM

#print axioms VasiuICM.span_pair_eq_top_of_basicOpen_cover
#print axioms VasiuICM.ringHom_surjective_of_two_basicOpen_cover
#print axioms VasiuICM.finiteCubicChart_algebraMap_surjective
