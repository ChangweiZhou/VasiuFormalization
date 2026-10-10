import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Origin ideals under epimorphisms compatible with split augmentations

An epimorphism of rings over a common augmentation quotient carries the
source augmentation ideal onto the target one, provided the source
augmentation has a section. This will be applied to the actual ring map of
an open neighbourhood restriction; surjectivity of that ring map is not
assumed.
-/

namespace VasiuICM
open CategoryTheory
universe u

theorem ker_eq_map_ker_of_split_augmentation_epi
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (εB : B →+* A) (εC : C →+* A) (r : A →+* B) (f : B →+* C)
    [Epi (CommRingCat.ofHom f)]
    (hr : εB.comp r = RingHom.id A) (hf : εC.comp f = εB) :
    RingHom.ker εC = Ideal.map f (RingHom.ker εB) := by
  let J : Ideal C := Ideal.map f (RingHom.ker εB)
  let q : C →+* C ⧸ J := Ideal.Quotient.mk J
  let b : A →+* C ⧸ J := (q.comp f).comp r
  have hfactor : ∀ x : B, q (f x) = b (εB x) := by
    intro x
    have hx : x - r (εB x) ∈ RingHom.ker εB := by
      change εB (x - r (εB x)) = 0
      rw [map_sub]
      have hh := RingHom.congr_fun hr (εB x)
      change εB (r (εB x)) = εB x at hh
      rw [hh, sub_self]
    have hq : q (f (x - r (εB x))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f hx)
    rw [map_sub, map_sub] at hq
    exact sub_eq_zero.mp hq
  have hcomp : CommRingCat.ofHom f ≫ CommRingCat.ofHom q =
      CommRingCat.ofHom f ≫ CommRingCat.ofHom (b.comp εC) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change q (f x) = b (εC (f x))
    have hh := RingHom.congr_fun hf x
    change εC (f x) = εB x at hh
    rw [hh]
    exact hfactor x
  have hqcat : CommRingCat.ofHom q = CommRingCat.ofHom (b.comp εC) :=
    (cancel_epi (CommRingCat.ofHom f)).mp hcomp
  have hqring : q = b.comp εC := congrArg CommRingCat.Hom.hom hqcat
  apply le_antisymm
  · intro z hz
    change εC z = 0 at hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q z = 0
    rw [hqring, RingHom.comp_apply, hz, map_zero]
  · apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change εC (f z) = 0
    have hh := RingHom.congr_fun hf z
    change εC (f z) = εB z at hh
    exact hh.trans hz

end VasiuICM
