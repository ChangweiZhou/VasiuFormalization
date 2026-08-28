import RequestProject.Concrete.HopfIdeal

/-!
# Hopf ideals from surjections onto a plain algebra

`HopfIdeal.kerOfSurjective` shows that the kernel of a surjective morphism of
Hopf algebras is a Hopf ideal.  In descent situations the target of the
surjection is built before it is known to carry a Hopf structure — the
descended coordinate algebra of a closed cover is the basic example — so the
Hopf structure of the target cannot be an input.

This file records the version which does not need it:
`HopfIdeal.kerOfSurjectiveAlgHom` builds a Hopf ideal out of a surjective
homomorphism of algebras `f : A →ₐ[k] C` from a Hopf algebra `A` to a plain
commutative algebra `C`, provided the kernel of `f` is killed by the counit,
is stable under the antipode, and is a coideal in the weak sense that `f ⊗ f`
kills its comultiplication.  `HopfIdeal.kerOfSurjective` is the special case
where `C` is a Hopf algebra and `f` a morphism of Hopf algebras
(`kerOfSurjectiveAlgHom_eq_kerOfSurjective`).
-/

open TensorProduct

namespace VasiuICM

universe u v w

namespace HopfIdeal

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [HopfAlgebra k A]

/-- If a surjective algebra map `f` kills the comultiplication of `a` after
tensoring with itself, then `Δ a` already lies in `ker f ⊗ A + A ⊗ ker f`. -/
theorem mem_idealTensorSum_of_map_eq_zero {C : Type w} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (hf : Function.Surjective f) {x : A ⊗[k] A}
    (hx : TensorProduct.map f.toLinearMap f.toLinearMap x = 0) :
    x ∈ idealTensorSum k (RingHom.ker f.toRingHom) := by
  classical
  set K : Ideal A := RingHom.ker f.toRingHom with hK
  let q := Ideal.Quotient.mkₐ k K
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := f) hf
  have hcomp : e.toLinearMap.comp q.toLinearMap = f.toLinearMap := by
    ext a
    exact Ideal.quotientKerAlgEquivOfSurjective_mk hf a
  have hzero : TensorProduct.map e.toLinearMap e.toLinearMap
      (TensorProduct.map q.toLinearMap q.toLinearMap x) = 0 := by
    have h1 : TensorProduct.map (e.toLinearMap ∘ₗ q.toLinearMap)
        (e.toLinearMap ∘ₗ q.toLinearMap) x = 0 := by
      rw [hcomp]; exact hx
    rwa [TensorProduct.map_comp, LinearMap.comp_apply] at h1
  have hebij : Function.Bijective e.toLinearMap := e.bijective
  have hinj : Function.Injective
      (TensorProduct.map e.toLinearMap e.toLinearMap) :=
    (TensorProduct.map_bijective hebij hebij).injective
  have : TensorProduct.map q.toLinearMap q.toLinearMap x = 0 := by
    apply hinj
    rw [hzero, map_zero]
  exact mem_idealTensorSum_iff_map_quotient_eq_zero.mpr this

/-- **The kernel of a surjective algebra map compatible with the Hopf
structure is a Hopf ideal**, with no Hopf structure required on the target.

The three hypotheses are exactly that the kernel is killed by the counit, is
a coideal (`f ⊗ f` kills the comultiplication of its elements) and is stable
under the antipode. -/
noncomputable def kerOfSurjectiveAlgHom {C : Type w} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (hf : Function.Surjective f)
    (hcounit : ∀ a : A, f a = 0 → Coalgebra.counit (R := k) a = 0)
    (hcomul : ∀ a : A, f a = 0 →
      TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) a) = 0)
    (hantipode : ∀ a : A, f a = 0 → f (HopfAlgebra.antipode k a) = 0) :
    HopfIdeal k A where
  toIdeal := RingHom.ker f.toRingHom
  comul_mem a ha :=
    mem_idealTensorSum_of_map_eq_zero f hf (hcomul a ha)
  counit_zero a ha := hcounit a ha
  antipode_mem a ha := hantipode a ha

@[simp]
theorem kerOfSurjectiveAlgHom_toIdeal {C : Type w} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (hf : Function.Surjective f) (hcounit) (hcomul) (hantipode) :
    (kerOfSurjectiveAlgHom f hf hcounit hcomul hantipode).toIdeal =
      RingHom.ker f.toRingHom := rfl

/-- The Hopf-algebra version is the special case of the algebra version. -/
theorem kerOfSurjectiveAlgHom_eq_kerOfSurjective {C : Type w} [CommRing C]
    [HopfAlgebra k C] (f : A →ₐc[k] C) (hf : Function.Surjective f)
    (hcounit) (hcomul) (hantipode) :
    kerOfSurjectiveAlgHom (f : A →ₐ[k] C) hf hcounit hcomul hantipode =
      kerOfSurjective f hf :=
  HopfIdeal.ext rfl

end HopfIdeal

end VasiuICM
