import Mathlib

/-!
# Transport of coalgebra, bialgebra and Hopf structures along an algebra equivalence

Mathlib constructs Hopf structures on tensor products, monoid algebras and the
base ring, but it has no mechanism for moving a Hopf structure across an
isomorphism of algebras.  This file supplies that mechanism, in the form needed
by the chart descent of this project: given an `S`-algebra equivalence
`e : C ≃ₐ[S] D` and a coalgebra / bialgebra / Hopf structure on `D`, the
structure

```
comul_C = (e⁻¹ ⊗ e⁻¹) ∘ comul_D ∘ e,   counit_C = counit_D ∘ e,
antipode_C = e⁻¹ ∘ antipode_D ∘ e
```

makes `C` a coalgebra / bialgebra / Hopf algebra, and `e` an isomorphism of
those structures.

## Main definitions

* `VasiuICM.HopfTransport.transportCoalgebra`;
* `VasiuICM.HopfTransport.transportBialgebra`;
* `VasiuICM.HopfTransport.transportHopfAlgebra`.

## Main statements

Beyond the axioms themselves, the file records the computation rules
`transportComul_apply`, `transportCounit_apply`, `transportAntipode_apply` and
their `e.symm` companions, which are what downstream chart arguments actually
use.

Everything here is unconditional: no flatness, finiteness or commutativity
assumption is needed.
-/

open TensorProduct

universe u v w

namespace VasiuICM

namespace HopfTransport

section Coalgebra

variable {S : Type u} [CommSemiring S] {C : Type v} {D : Type w}
variable [Semiring C] [Algebra S C] [Semiring D] [Bialgebra S D] (e : C ≃ₐ[S] D)

/-- The comultiplication of `D` transported to `C` along `e`. -/
noncomputable def transportComul : C →ₗ[S] C ⊗[S] C :=
  TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap ∘ₗ
    Coalgebra.comul (R := S) ∘ₗ e.toLinearMap

/-- The counit of `D` transported to `C` along `e`. -/
noncomputable def transportCounit : C →ₗ[S] S :=
  Coalgebra.counit (R := S) ∘ₗ e.toLinearMap

theorem transportComul_apply (x : C) :
    transportComul e x = TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
      (Coalgebra.comul (R := S) (e x)) := rfl

theorem transportCounit_apply (x : C) :
    transportCounit e x = Coalgebra.counit (R := S) (e x) := rfl

theorem transportComul_symm_apply (d : D) :
    transportComul e (e.symm d) = TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
      (Coalgebra.comul (R := S) d) := by
  simp [transportComul]

theorem transportCounit_symm_apply (d : D) :
    transportCounit e (e.symm d) = Coalgebra.counit (R := S) d := by
  simp [transportCounit]

theorem rTensor_transportComul_map (z : D ⊗[S] D) :
    (transportComul e).rTensor C
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z) =
      TensorProduct.map (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap)
        e.symm.toLinearMap ((Coalgebra.comul (R := S)).rTensor D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d₁ d₂ => simp [transportComul_symm_apply]
  | add a b ha hb => simp [ha, hb]

theorem lTensor_transportComul_map (z : D ⊗[S] D) :
    (transportComul e).lTensor C
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z) =
      TensorProduct.map e.symm.toLinearMap
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap)
        ((Coalgebra.comul (R := S)).lTensor D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d₁ d₂ => simp [transportComul_symm_apply]
  | add a b ha hb => simp [ha, hb]

theorem rTensor_transportCounit_map (z : D ⊗[S] D) :
    (transportCounit e).rTensor C
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z) =
      TensorProduct.map LinearMap.id e.symm.toLinearMap
        ((Coalgebra.counit (R := S)).rTensor D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d₁ d₂ => simp [transportCounit_symm_apply]
  | add a b ha hb => simp [ha, hb]

theorem lTensor_transportCounit_map (z : D ⊗[S] D) :
    (transportCounit e).lTensor C
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z) =
      TensorProduct.map e.symm.toLinearMap LinearMap.id
        ((Coalgebra.counit (R := S)).lTensor D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d₁ d₂ => simp [transportCounit_symm_apply]
  | add a b ha hb => simp [ha, hb]

/-- Coassociativity of the transported comultiplication. -/
theorem transport_coassoc :
    TensorProduct.assoc S C C C ∘ₗ (transportComul e).rTensor C ∘ₗ transportComul e =
      (transportComul e).lTensor C ∘ₗ transportComul e := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, transportComul_apply]
  rw [rTensor_transportComul_map, lTensor_transportComul_map]
  have h := TensorProduct.map_map_assoc (R := S) e.symm.toLinearMap e.symm.toLinearMap
    e.symm.toLinearMap ((Coalgebra.comul (R := S)).rTensor D (Coalgebra.comul (R := S) (e x)))
  rw [← h, Coalgebra.coassoc_apply]

/-- The left counitality law for the transported structure. -/
theorem transport_rTensor_counit :
    (transportCounit e).rTensor C ∘ₗ transportComul e = TensorProduct.mk S S C 1 := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, transportComul_apply, TensorProduct.mk_apply]
  rw [rTensor_transportCounit_map, Coalgebra.rTensor_counit_comul, TensorProduct.map_tmul]
  simp

/-- The right counitality law for the transported structure. -/
theorem transport_lTensor_counit :
    (transportCounit e).lTensor C ∘ₗ transportComul e = (TensorProduct.mk S C S).flip 1 := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, transportComul_apply, TensorProduct.mk_apply,
    LinearMap.flip_apply]
  rw [lTensor_transportCounit_map, Coalgebra.lTensor_counit_comul, TensorProduct.map_tmul]
  simp

/-- **Transport of a coalgebra structure along an algebra equivalence.** -/
noncomputable def transportCoalgebra : Coalgebra S C where
  comul := transportComul e
  counit := transportCounit e
  coassoc := transport_coassoc e
  rTensor_counit_comp_comul := transport_rTensor_counit e
  lTensor_counit_comp_comul := transport_lTensor_counit e

/-- On the tensor square the linear comparison map is the algebra map. -/
theorem map_symm_eq_algMap (z : D ⊗[S] D) :
    TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z
      = Algebra.TensorProduct.map (e.symm : D →ₐ[S] C) (e.symm : D →ₐ[S] C) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

/-- The transported comultiplication is multiplicative. -/
theorem transportComul_mul (a b : C) :
    transportComul e (a * b) = transportComul e a * transportComul e b := by
  rw [transportComul_apply, transportComul_apply, transportComul_apply, map_mul,
    Bialgebra.comul_mul, map_symm_eq_algMap, map_symm_eq_algMap, map_symm_eq_algMap, map_mul]

/-- The transported comultiplication preserves `1`. -/
theorem transportComul_one : transportComul e 1 = 1 := by
  rw [transportComul_apply, map_one, Bialgebra.comul_one, map_symm_eq_algMap, map_one]

/-- **Transport of a bialgebra structure along an algebra equivalence.** -/
noncomputable def transportBialgebra : Bialgebra S C :=
  letI : Coalgebra S C := transportCoalgebra e
  Bialgebra.mk' S C
    (by
      show transportCounit e 1 = 1
      simp [transportCounit_apply])
    (fun {a b} => by
      show transportCounit e (a * b) = transportCounit e a * transportCounit e b
      simp [transportCounit_apply, Bialgebra.counit_mul])
    (transportComul_one e)
    (fun {a b} => transportComul_mul e a b)

end Coalgebra

section Hopf

variable {S : Type u} [CommSemiring S] {C : Type v} {D : Type w}
variable [Semiring C] [Algebra S C] [Semiring D] [HopfAlgebra S D] (e : C ≃ₐ[S] D)

/-- The antipode of `D` transported to `C` along `e`. -/
noncomputable def transportAntipode : C →ₗ[S] C :=
  e.symm.toLinearMap ∘ₗ HopfAlgebra.antipode S ∘ₗ e.toLinearMap

theorem transportAntipode_apply (x : C) :
    transportAntipode e x = e.symm (HopfAlgebra.antipode S (e x)) := rfl

theorem transportAntipode_symm_apply (d : D) :
    transportAntipode e (e.symm d) = e.symm (HopfAlgebra.antipode S d) := by
  simp [transportAntipode]

theorem rTensor_transportAntipode_map (z : D ⊗[S] D) :
    (transportAntipode e).rTensor C
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z) =
      TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
        ((HopfAlgebra.antipode S).rTensor D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d₁ d₂ => simp [transportAntipode_symm_apply]
  | add a b ha hb => simp [ha, hb]

theorem lTensor_transportAntipode_map (z : D ⊗[S] D) :
    (transportAntipode e).lTensor C
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z) =
      TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
        ((HopfAlgebra.antipode S).lTensor D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d₁ d₂ => simp [transportAntipode_symm_apply]
  | add a b ha hb => simp [ha, hb]

/-- Multiplication commutes with the transported tensor comparison. -/
theorem mul'_map_symm (z : D ⊗[S] D) :
    LinearMap.mul' S C (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap z) =
      e.symm (LinearMap.mul' S D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d₁ d₂ => simp
  | add a b ha hb => simp [ha, hb]

/-- The first antipode axiom for the transported structure. -/
theorem transport_mul_antipode_rTensor_comul :
    LinearMap.mul' S C ∘ₗ (transportAntipode e).rTensor C ∘ₗ transportComul e =
      Algebra.linearMap S C ∘ₗ transportCounit e := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, transportComul_apply, transportCounit_apply,
    Algebra.linearMap_apply]
  rw [rTensor_transportAntipode_map, mul'_map_symm,
    HopfAlgebra.mul_antipode_rTensor_comul_apply]
  simp

/-- The second antipode axiom for the transported structure. -/
theorem transport_mul_antipode_lTensor_comul :
    LinearMap.mul' S C ∘ₗ (transportAntipode e).lTensor C ∘ₗ transportComul e =
      Algebra.linearMap S C ∘ₗ transportCounit e := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, transportComul_apply, transportCounit_apply,
    Algebra.linearMap_apply]
  rw [lTensor_transportAntipode_map, mul'_map_symm,
    HopfAlgebra.mul_antipode_lTensor_comul_apply]
  simp

/-- **Transport of a Hopf structure along an algebra equivalence.** -/
noncomputable def transportHopfAlgebra : HopfAlgebra S C :=
  letI : Bialgebra S C := transportBialgebra e
  { antipode := transportAntipode e
    mul_antipode_rTensor_comul := transport_mul_antipode_rTensor_comul e
    mul_antipode_lTensor_comul := transport_mul_antipode_lTensor_comul e }

/-- The counit of the transported Hopf structure. -/
theorem counit_transportHopfAlgebra :
    letI := transportHopfAlgebra e
    (Coalgebra.counit (R := S) (A := C)) = transportCounit e := rfl

/-- The comultiplication of the transported Hopf structure. -/
theorem comul_transportHopfAlgebra :
    letI := transportHopfAlgebra e
    (Coalgebra.comul (R := S) (A := C)) = transportComul e := rfl

/-- The antipode of the transported Hopf structure. -/
theorem antipode_transportHopfAlgebra :
    letI := transportHopfAlgebra e
    (HopfAlgebra.antipode S (A := C)) = transportAntipode e := rfl

end Hopf

end HopfTransport

end VasiuICM
