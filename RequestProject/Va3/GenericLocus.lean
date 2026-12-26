import RequestProject.Conditional.IntegralCanonicalModelGeometry
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The generic point of `Spec O` lies in every basic open of a nonzero section

For a domain `O`, the image of `Spec Frac(O) → Spec O` lies in `D(π)` for every global section
`π ≠ 0`. Used to show that maps out of generic fibres land in the generic locus.
-/

noncomputable section

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory

theorem range_genericInclusion_le_basicOpen (O : Type) [CommRing O] [IsDomain O]
    (π : Γ(baseScheme O, ⊤)) (hπ : π ≠ 0) :
    Set.range (genericInclusion O).base ⊆ ((baseScheme O).basicOpen π : Set (baseScheme O)) := by
  set a : O := (Scheme.ΓSpecIso (CommRingCat.of O)).hom π
  have ha : π = (Scheme.ΓSpecIso (CommRingCat.of O)).inv a := by
    change π = ((Scheme.ΓSpecIso (CommRingCat.of O)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of O)).inv) π
    rw [Iso.hom_inv_id]; rfl
  have ha0 : a ≠ 0 := fun h => hπ (by rw [ha, h]; exact map_zero _)
  have hb : (baseScheme O).basicOpen π = PrimeSpectrum.basicOpen a := by
    rw [ha]; exact basicOpen_eq_of_affine (R := CommRingCat.of O) a
  rintro _ ⟨x, rfl⟩
  rw [hb]
  change a ∉ Ideal.comap (algebraMap O (FractionRing O)) x.asIdeal
  have hx : x.asIdeal = ⊥ := by
    have := x.isPrime
    exact (Ideal.eq_bot_or_top x.asIdeal).resolve_right this.ne_top
  rw [hx, Ideal.comap_bot_of_injective _
    (IsFractionRing.injective O (FractionRing O))]
  exact ha0

end VasiuICM.ICMGeometry
