import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty

/-! Universal closedness can be checked on a finite open cover of the source.
The finite hypothesis is essential: no locality on arbitrary source covers
is asserted. The proof uses actual base-changed covers and finite closed unions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace VasiuICM
universe u v
variable {X Y : Scheme.{u}}

theorem isClosedMap_of_finite_openCover (C : Scheme.OpenCover.{v} X)
    [Finite C.I₀] (f : X ⟶ Y)
    (hc : ∀ i, IsClosedMap (C.f i ≫ f)) : IsClosedMap f := by
  intro s hs
  have he : f '' s = ⋃ i : C.I₀, (C.f i ≫ f) '' ((C.f i) ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, z, hz⟩ := C.exists_eq x
      exact Set.mem_iUnion.mpr ⟨i, z, by simpa only [Set.mem_preimage, hz] using! hx,
        by simpa only [Scheme.Hom.comp_apply, hz]⟩
    · intro hy
      obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨C.f i z, hz, rfl⟩
  rw [he]
  exact isClosed_iUnion_of_finite (fun i => hc i _ (hs.preimage (C.f i).continuous))

theorem universallyClosed_of_finite_openCover (C : Scheme.OpenCover.{v} X)
    [Finite C.I₀] (f : X ⟶ Y)
    (hc : ∀ i, UniversallyClosed (C.f i ≫ f)) : UniversallyClosed f := by
  constructor
  intro X' Y' i₁ i₂ f' H
  let D := C.pullback₁ i₁
  letI : Finite D.I₀ := inferInstanceAs (Finite C.I₀)
  apply isClosedMap_of_finite_openCover D f'
  intro i
  letI : UniversallyClosed (C.f i ≫ f) := hc i
  exact UniversallyClosed.universally_isClosedMap
    (pullback.snd i₁ (C.f i)) i₂ ((D.f i) ≫ f')
    ((IsPullback.of_hasPullback i₁ (C.f i)).paste_horiz H)

end VasiuICM
#print axioms VasiuICM.universallyClosed_of_finite_openCover
