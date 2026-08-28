import Mathlib.RingTheory.Etale.Basic
import RequestProject.Conditional.SourceDerivedHorizontalLocalization

/-!
# Genuine finite-product factors of étale algebras

This module supplies the genuine product-factor step required after localizing a
raw stage decomposition.  It does not identify one selected factor with the
whole product.
-/

namespace VasiuICM.Conditional

universe u v w x

/-- **Localized product-factor theorem, standard projection fact.**  For this
finite product, formal étaleness and finite presentation descend to every
projection factor.  This is the standard atomic finite-product interface used
in the informal selected-factor argument; it mentions no tower or section. -/
structure FiniteProductEtaleFactorPackage
    (A : Type u) (ι : Type v) (F : ι → Type w)
    [CommRing A] [Finite ι] [∀ j, CommRing (F j)] [∀ j, Algebra A (F j)] : Prop where
  factor : Algebra.Etale A (∀ j, F j) → ∀ j, Algebra.Etale A (F j)

/-- **Genuine localized product-factor theorem.**  If an étale algebra is
actually decomposed as a finite product, every genuine factor is étale.  This
is the product projection used in the informal propagation proof, not transport
across an equivalence between the whole product and one factor. -/
theorem Algebra.Etale.factor_of_pi_equiv
    {A : Type u} {C : Type x} {ι : Type v} {F : ι → Type w}
    [CommRing A] [CommRing C] [Finite ι]
    [∀ j, CommRing (F j)] [Algebra A C] [∀ j, Algebra A (F j)]
    (P : FiniteProductEtaleFactorPackage A ι F)
    (e : C ≃ₐ[A] (∀ j, F j)) (hC : Algebra.Etale A C) (j : ι) :
    Algebra.Etale A (F j) := by
  letI : Algebra.Etale A C := hC
  exact P.factor (Algebra.Etale.of_equiv e) j

end VasiuICM.Conditional
