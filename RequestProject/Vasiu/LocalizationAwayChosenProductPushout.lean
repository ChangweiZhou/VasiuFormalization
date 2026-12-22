import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! # Pushout of chosen principal localizations

The four chosen rings and both supplied restriction maps occur in the
statement. The colimit is constructed directly from the three localization
properties and the two pointwise base-map equations.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open CategoryTheory Limits

universe u

/-- Chosen localizations away from `x`, `y`, and `x * y`, with the supplied
base-compatible maps, form a pushout of commutative rings. -/
theorem chosenLocalizationAwayProduct_isPushout
    {R Sx Sy P : Type u} [CommRing R] [CommRing Sx] [CommRing Sy] [CommRing P]
    [Algebra R Sx] [Algebra R Sy] [Algebra R P]
    (x y : R)
    [locX : IsLocalization.Away x Sx]
    [locY : IsLocalization.Away y Sy]
    [locP : IsLocalization.Away (x * y) P]
    (ix : Sx →+* P) (iy : Sy →+* P)
    (hix : ∀ r : R, ix (algebraMap R Sx r) = algebraMap R P r)
    (hiy : ∀ r : R, iy (algebraMap R Sy r) = algebraMap R P r) :
    IsPushout
      (CommRingCat.ofHom (algebraMap R Sx))
      (CommRingCat.ofHom (algebraMap R Sy))
      (CommRingCat.ofHom ix)
      (CommRingCat.ofHom iy) := by
  let f : CommRingCat.of R ⟶ CommRingCat.of Sx :=
    CommRingCat.ofHom (algebraMap R Sx)
  let g : CommRingCat.of R ⟶ CommRingCat.of Sy :=
    CommRingCat.ofHom (algebraMap R Sy)
  let ix' : CommRingCat.of Sx ⟶ CommRingCat.of P := CommRingCat.ofHom ix
  let iy' : CommRingCat.of Sy ⟶ CommRingCat.of P := CommRingCat.ofHom iy
  change IsPushout f g ix' iy'
  have hw : f ≫ ix' = g ≫ iy' := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change ix (algebraMap R Sx r) = iy (algebraMap R Sy r)
    rw [hix, hiy]
  refine { w := hw, isColimit' := ⟨?_⟩ }
  apply PushoutCocone.isColimitAux'
  intro s
  let k : R →+* s.pt := s.inl.hom.comp (algebraMap R Sx)
  have hk (r : R) : k r = s.inr.hom (algebraMap R Sy r) := by
    exact congrArg (fun q : CommRingCat.of R ⟶ s.pt => q.hom r) s.condition
  have hx : IsUnit (k x) :=
    IsUnit.map s.inl.hom
      (IsLocalization.Away.algebraMap_isUnit (S := Sx) x)
  have hy : IsUnit (k y) := by
    rw [hk]
    exact IsUnit.map s.inr.hom
      (IsLocalization.Away.algebraMap_isUnit (S := Sy) y)
  have hxy : IsUnit (k (x * y)) := by
    rw [map_mul]
    exact hx.mul hy
  let l : P →+* s.pt := IsLocalization.Away.lift (x * y) hxy
  have hl (r : R) : l (algebraMap R P r) = k r :=
    IsLocalization.Away.lift_eq (x * y) hxy r
  refine ⟨CommRingCat.ofHom l, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    apply RingHom.ext
    intro r
    change l (ix (algebraMap R Sx r)) = s.inl.hom (algebraMap R Sx r)
    simpa only [hix] using! hl r
  · apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers y)
    apply RingHom.ext
    intro r
    change l (iy (algebraMap R Sy r)) = s.inr.hom (algebraMap R Sy r)
    rw [hiy, hl, hk]
  · intro m hm₁ _
    apply CommRingCat.hom_ext
    change (m.hom : P →+* s.pt) = l
    apply IsLocalization.ringHom_ext (S := P) (Submonoid.powers (x * y))
    apply RingHom.ext
    intro r
    change m.hom (algebraMap R P r) = l (algebraMap R P r)
    rw [hl]
    have hm₁' := congrArg
      (fun q : CommRingCat.of Sx ⟶ s.pt => q.hom (algebraMap R Sx r)) hm₁
    change m.hom (ix (algebraMap R Sx r)) = k r at hm₁'
    simpa only [hix] using! hm₁'

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.chosenLocalizationAwayProduct_isPushout
