import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Focused conormal lemma. Conormal injectivity uses contraction of the square ideal,
not any unproved cotangent base-change theorem. -/
noncomputable section
namespace VasiuICM.FaithfulFlatSmoothDescent
open Algebra.Extension

variable {D E B C : Type*} [CommRing D] [CommRing E] [CommRing B] [CommRing C]
  [Algebra D B] [Algebra E C] [Algebra D E] [Algebra B C]
  [Algebra D C] [IsScalarTower D E C]

 theorem conormalMap_injective
    (P : Algebra.Extension D B) (Q : Algebra.Extension E C)
    [Algebra P.Ring Q.Ring] [Module.FaithfullyFlat P.Ring Q.Ring]
    (f : P.Hom Q) (hf : f.toRingHom = algebraMap P.Ring Q.Ring)
    (hker : Q.ker = P.ker.map (algebraMap P.Ring Q.Ring)) :
    Function.Injective (Cotangent.map f) := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hz : Cotangent.map f (x-y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨z, hzrep⟩ := Cotangent.mk_surjective (x-y)
  rw [← hzrep] at hz ⊢
  rw [Cotangent.map_mk, Cotangent.mk_eq_zero_iff] at hz
  rw [Cotangent.mk_eq_zero_iff]
  change f.toRingHom z.val ∈ Q.ker ^ 2 at hz
  rw [hf, hker, ← Ideal.map_pow] at hz
  have hz' : z.val ∈ (Ideal.map (algebraMap P.Ring Q.Ring) (P.ker ^ 2)).comap
      (algebraMap P.Ring Q.Ring) := hz
  rwa [Ideal.comap_map_eq_self_of_faithfullyFlat] at hz'

end VasiuICM.FaithfulFlatSmoothDescent
#print axioms VasiuICM.FaithfulFlatSmoothDescent.conormalMap_injective
