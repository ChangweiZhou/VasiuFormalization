import RequestProject.Vasiu.WeierstrassCubicNormalizedComparison

/-! # Normalized chart data and arbitrary affine restriction

This small interface records the literal coordinate equations of a map into
the Y or Z chart. Restriction along a ring map preserves the data, and the
proved normalized comparison adapters then compare maps with zero cross minors.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def normalizedChartRing : Bool → Type u
  | false => AffineCoordinateRing W
  | true => YAffineRing W

instance (b : Bool) : CommRing (normalizedChartRing W b) := by
  cases b <;> dsimp only [normalizedChartRing] <;> infer_instance

def normalizedChartBase (b : Bool) : A →+* normalizedChartRing W b :=
  match b with
  | false => algebraMap A (AffineCoordinateRing W)
  | true => (algebraMap A (YAffineRing W) : A →+* YAffineRing W)

def normalizedChartCoord : (b : Bool) → Fin 3 → normalizedChartRing W b
  | false => ![affineX W, affineY W, 1]
  | true => ![affineU W, 1, affineV W]

def normalizedChartPivot (b : Bool) : Fin 3 := if b then 1 else 2

def normalizedChartInclusion : (b : Bool) →
    Spec (CommRingCat.of (normalizedChartRing W b)) ⟶ projectiveScheme W
  | false => affineChartInclusion W
  | true => (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι

structure NormalizedCubicChart {R : Type u} [CommRing R]
    (base : A →+* R) (P : Fin 3 → R) where
  isY : Bool
  hom : normalizedChartRing W isY →+* R
  inverse : R
  inverse_spec : P (normalizedChartPivot isY) * inverse = 1
  base_spec : ∀ a, hom (normalizedChartBase W isY a) = base a
  coord_spec : ∀ i, hom (normalizedChartCoord W isY i) = P i * inverse

namespace NormalizedCubicChart
variable {W} {R S : Type u} [CommRing R] [CommRing S]
variable {base : A →+* R} {P : Fin 3 → R}

def toScheme (C : NormalizedCubicChart W base P) :
    Spec (CommRingCat.of R) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom C.hom) ≫ normalizedChartInclusion W C.isY

def map (C : NormalizedCubicChart W base P) (f : R →+* S) :
    NormalizedCubicChart W (f.comp base) (fun i => f (P i)) where
  isY := C.isY
  hom := f.comp C.hom
  inverse := f C.inverse
  inverse_spec := by simpa only [map_mul, map_one] using! congrArg f C.inverse_spec
  base_spec a := congrArg f (C.base_spec a)
  coord_spec i := by
    simpa only [RingHom.comp_apply, map_mul] using! congrArg f (C.coord_spec i)

theorem map_toScheme (C : NormalizedCubicChart W base P) (f : R →+* S) :
    (C.map f).toScheme = Spec.map (CommRingCat.ofHom f) ≫ C.toScheme := by
  simp only [toScheme, map, ← Category.assoc, ← Spec.map_comp] <;> rfl

theorem compare {base' : A →+* R} {Q : Fin 3 → R}
    (C : NormalizedCubicChart W base P) (D : NormalizedCubicChart W base' Q)
    (hb : base = base') (hc : ∀ i j, P i * Q j = P j * Q i) :
    C.toScheme = D.toScheme := by
  obtain ⟨cy, cf, cs, hcs, hcb, hcc⟩ := C
  obtain ⟨dy, df, ds, hds, hdb, hdc⟩ := D
  subst base'
  cases cy <;> cases dy
  · apply normalizedZZ_compare W P Q cs ds hcs hds hc cf df
    · intro a
      exact (hcb a).trans (hdb a).symm
    · exact hcc 0
    · exact hcc 1
    · exact hdc 0
    · exact hdc 1
  · symm
    apply normalizedYZ_compare W Q P ds cs hds hcs
        (fun i j => by simpa only [mul_comm] using! (hc j i)) df cf
    · intro a
      exact (hdb a).trans (hcb a).symm
    · exact hdc 0
    · exact hdc 2
    · exact hcc 0
    · exact hcc 1
  · apply normalizedYZ_compare W P Q cs ds hcs hds hc cf df
    · intro a
      exact (hcb a).trans (hdb a).symm
    · exact hcc 0
    · exact hcc 2
    · exact hdc 0
    · exact hdc 1
  · apply normalizedYY_compare W P Q cs ds hcs hds hc cf df
    · intro a
      exact (hcb a).trans (hdb a).symm
    · exact hcc 0
    · exact hcc 2
    · exact hdc 0
    · exact hdc 2

end NormalizedCubicChart
end VasiuICM.WeierstrassCubic
