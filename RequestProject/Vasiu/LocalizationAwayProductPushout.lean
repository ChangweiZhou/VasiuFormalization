import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! # Pushout of two principal localizations

For an arbitrary commutative ring, localization at a product is the
categorical pushout of the two individual principal localizations.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open CategoryTheory Limits

universe u

/-- Inverting a product is the pushout of the two individual localizations. -/
theorem clearedYZIntersectionAwayProduct_isPushout {R : Type u} [CommRing R] (x y : R) :
    IsPushout
      (CommRingCat.ofHom (algebraMap R (Localization.Away x)))
      (CommRingCat.ofHom (algebraMap R (Localization.Away y)))
      (CommRingCat.ofHom
        (IsLocalization.Away.awayToAwayRight
          (S := Localization.Away x) (P := Localization.Away (x * y)) x y))
      (CommRingCat.ofHom
        (IsLocalization.Away.awayToAwayLeft
          (S := Localization.Away y) (P := Localization.Away (x * y)) y x)) := by
  let f : CommRingCat.of R ⟶ CommRingCat.of (Localization.Away x) :=
    CommRingCat.ofHom (algebraMap R (Localization.Away x))
  let g : CommRingCat.of R ⟶ CommRingCat.of (Localization.Away y) :=
    CommRingCat.ofHom (algebraMap R (Localization.Away y))
  let ix : CommRingCat.of (Localization.Away x) ⟶
      CommRingCat.of (Localization.Away (x * y)) :=
    CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight
      (S := Localization.Away x) (P := Localization.Away (x * y)) x y)
  let iy : CommRingCat.of (Localization.Away y) ⟶
      CommRingCat.of (Localization.Away (x * y)) :=
    CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away y) (P := Localization.Away (x * y)) y x)
  change IsPushout f g ix iy
  have hw : f ≫ ix = g ≫ iy := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x * y)) x y
          (algebraMap R (Localization.Away x) r) =
      IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x * y)) y x
          (algebraMap R (Localization.Away y) r)
    rw [IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]
  refine { w := hw, isColimit' := ⟨?_⟩ }
  apply PushoutCocone.isColimitAux'
  intro s
  let k : R →+* s.pt := s.inl.hom.comp (algebraMap R (Localization.Away x))
  have hk (r : R) : k r = s.inr.hom (algebraMap R (Localization.Away y) r) := by
    exact congrArg (fun q : CommRingCat.of R ⟶ s.pt => q.hom r) s.condition
  have hx : IsUnit (k x) :=
    IsUnit.map s.inl.hom
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x)
  have hy : IsUnit (k y) := by
    rw [hk]
    exact IsUnit.map s.inr.hom
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y) y)
  have hxy : IsUnit (k (x * y)) := by
    rw [map_mul]
    exact hx.mul hy
  let l : Localization.Away (x * y) →+* s.pt :=
    IsLocalization.Away.lift (x * y) hxy
  have hl (r : R) : l (algebraMap R (Localization.Away (x * y)) r) = k r :=
    IsLocalization.Away.lift_eq (x * y) hxy r
  refine ⟨CommRingCat.ofHom l, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    apply RingHom.ext
    intro r
    change l (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x * y)) x y
          (algebraMap R (Localization.Away x) r)) =
      s.inl.hom (algebraMap R (Localization.Away x) r)
    simpa only [IsLocalization.Away.awayToAwayRight_eq] using! hl r
  · apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers y)
    apply RingHom.ext
    intro r
    change l (IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x * y)) y x
          (algebraMap R (Localization.Away y) r)) =
      s.inr.hom (algebraMap R (Localization.Away y) r)
    rw [IsLocalization.Away.awayToAwayLeft_eq, hl, hk]
  · intro m hm₁ _
    apply CommRingCat.hom_ext
    change (m.hom : Localization.Away (x * y) →+* s.pt) = l
    apply IsLocalization.ringHom_ext (S := Localization.Away (x * y))
      (Submonoid.powers (x * y))
    apply RingHom.ext
    intro r
    change m.hom (algebraMap R (Localization.Away (x * y)) r) =
      l (algebraMap R (Localization.Away (x * y)) r)
    rw [hl]
    have hm₁' := congrArg
      (fun q : CommRingCat.of (Localization.Away x) ⟶ s.pt =>
        q.hom (algebraMap R (Localization.Away x) r)) hm₁
    change m.hom (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x * y)) x y
          (algebraMap R (Localization.Away x) r)) = k r at hm₁'
    simpa only [IsLocalization.Away.awayToAwayRight_eq] using! hm₁'

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.clearedYZIntersectionAwayProduct_isPushout
