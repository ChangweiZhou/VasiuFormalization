import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Every generization of a point is represented in the actual prime
localization. This does not assert surjectivity of the localization map. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable (B : Type u) [CommRing B]

def localizationAtPointSpecMap (s : Spec (.of B)) :
    Spec (.of (Localization.AtPrime s.asIdeal)) ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B (Localization.AtPrime s.asIdeal)))

theorem localizationAtPoint_exists_of_specializes
    (s t : Spec (.of B)) (hts : t ⤳ s) :
    ∃ z : Spec (.of (Localization.AtPrime s.asIdeal)),
      localizationAtPointSpecMap B s z = t := by
  have hle : t.asIdeal ≤ s.asIdeal := (PrimeSpectrum.le_iff_specializes t s).mpr hts
  have hr : t ∈ Set.range
      (PrimeSpectrum.comap (algebraMap B (Localization.AtPrime s.asIdeal))) := by
    rw [PrimeSpectrum.localization_comap_range (Localization.AtPrime s.asIdeal)
      s.asIdeal.primeCompl]
    change Disjoint (s.asIdeal.primeCompl : Set B) (t.asIdeal : Set B)
    rw [Set.disjoint_left]
    intro a ha hat
    exact (show a ∉ s.asIdeal from ha) (hle hat)
  exact hr

end VasiuICM
#print axioms VasiuICM.localizationAtPoint_exists_of_specializes
