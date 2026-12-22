import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic

/-!
# The equalizer of two ideal quotients

For ideals `I, J` of a commutative ring `R`, the quotient `R ⧸ (I ⊓ J)` is
the fibre product of `R ⧸ I` and `R ⧸ J` over `R ⧸ (I ⊔ J)`.  This is the
ring-theoretic effectivity statement needed by the two-component reduction in
corrected AE.3: compatible chartwise counits land canonically back in the
global base ring when `I ⊓ J = ⊥`.
-/

namespace VasiuICM

universe u v

namespace TwoIdealQuotientEqualizer

variable {R : Type u} [CommRing R] (I J : Ideal R)

open scoped TensorProduct

/-- An exhaustive two-element indexing reduces an indexed intersection to one
binary intersection.  This is the lattice step used by the corrected-AE.3
`IND` reduction. -/
theorem inf_eq_iInf_of_exhaustive {ι : Type*} (K : ι → Ideal R) (left right : ι)
    (exhaustive : ∀ i, i = left ∨ i = right) :
    K left ⊓ K right = ⨅ i, K i := by
  apply le_antisymm
  · refine le_iInf fun i => ?_
    rcases exhaustive i with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right
  · exact le_inf (iInf_le K left) (iInf_le K right)

/-- The canonical map from the left quotient to the overlap quotient. -/
noncomputable def leftToOverlap : (R ⧸ I) →+* (R ⧸ I ⊔ J) :=
  Ideal.Quotient.factor le_sup_left

/-- The canonical map from the right quotient to the overlap quotient. -/
noncomputable def rightToOverlap : (R ⧸ J) →+* (R ⧸ I ⊔ J) :=
  Ideal.Quotient.factor le_sup_right

@[simp]
theorem leftToOverlap_mk (r : R) :
    leftToOverlap I J (Ideal.Quotient.mk I r) = Ideal.Quotient.mk (I ⊔ J) r :=
  rfl

@[simp]
theorem rightToOverlap_mk (r : R) :
    rightToOverlap I J (Ideal.Quotient.mk J r) = Ideal.Quotient.mk (I ⊔ J) r :=
  rfl

/-- Compatible pairs of functions on the two closed components. -/
def Compatible : Subring ((R ⧸ I) × (R ⧸ J)) where
  carrier := {x | leftToOverlap I J x.1 = rightToOverlap I J x.2}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change leftToOverlap I J (a.1 + b.1) = rightToOverlap I J (a.2 + b.2)
    simpa only [map_add] using! congrArg₂ (· + ·) ha hb
  mul_mem' := by
    intro a b ha hb
    change leftToOverlap I J (a.1 * b.1) = rightToOverlap I J (a.2 * b.2)
    simpa only [map_mul] using! congrArg₂ (· * ·) ha hb
  neg_mem' := by
    intro a ha
    change leftToOverlap I J (-a.1) = rightToOverlap I J (-a.2)
    simpa only [map_neg] using! congrArg Neg.neg ha

/-- The canonical compatible pair attached to an element of `R`. -/
noncomputable def fromBase : R →+* Compatible I J where
  toFun r := ⟨(Ideal.Quotient.mk I r, Ideal.Quotient.mk J r), by rfl⟩
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl
  map_zero' := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl

@[simp]
theorem fromBase_fst (r : R) : (fromBase I J r).1.1 = Ideal.Quotient.mk I r := rfl

@[simp]
theorem fromBase_snd (r : R) : (fromBase I J r).1.2 = Ideal.Quotient.mk J r := rfl

/-- The kernel of the compatible-pair map is exactly `I ⊓ J`. -/
theorem ker_fromBase : RingHom.ker (fromBase I J) = I ⊓ J := by
  ext r
  constructor
  · intro hr
    have hpair : (fromBase I J r).1 = (0 : Compatible I J).1 :=
      congrArg Subtype.val hr
    constructor
    · exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hpair)
    · exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hpair)
  · rintro ⟨hrI, hrJ⟩
    apply Subtype.ext
    apply Prod.ext
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr hrI
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr hrJ

/-- Every compatible pair of quotient classes comes from the base ring. -/
theorem fromBase_surjective : Function.Surjective (fromBase I J) := by
  intro x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.1.1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective x.1.2
  have habq : Ideal.Quotient.mk (I ⊔ J) a = Ideal.Quotient.mk (I ⊔ J) b := by
    calc
      Ideal.Quotient.mk (I ⊔ J) a =
          leftToOverlap I J (Ideal.Quotient.mk I a) := rfl
      _ = leftToOverlap I J x.1.1 := congrArg (leftToOverlap I J) ha
      _ = rightToOverlap I J x.1.2 := x.2
      _ = rightToOverlap I J (Ideal.Quotient.mk J b) :=
        congrArg (rightToOverlap I J) hb.symm
      _ = Ideal.Quotient.mk (I ⊔ J) b := rfl
  have hab : a - b ∈ I ⊔ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact habq
  rcases (Submodule.mem_sup.mp hab) with ⟨i, hi, j, hj, hij⟩
  refine ⟨a - i, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change Ideal.Quotient.mk I (a - i) = x.1.1
    rw [← ha, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hi, sub_zero]
  · change Ideal.Quotient.mk J (a - i) = x.1.2
    rw [← hb]
    apply (Submodule.Quotient.eq J).2
    have hrewrite : a - i = b + j := by
      apply (sub_eq_iff_eq_add).2
      calc
        a = (a - b) + b := (sub_add_cancel a b).symm
        _ = (i + j) + b := by rw [hij]
        _ = (b + j) + i := by abel
    rw [hrewrite, add_sub_cancel_left]
    exact hj

/-- The quotient by the intersection is the compatible-pair equalizer. -/
noncomputable def quotientInfEquivCompatible :
    (R ⧸ I ⊓ J) ≃+* Compatible I J := by
  let e₁ : (R ⧸ RingHom.ker (fromBase I J)) ≃+* Compatible I J :=
    RingHom.quotientKerEquivOfSurjective (fromBase_surjective I J)
  let e₀ : (R ⧸ I ⊓ J) ≃+* (R ⧸ RingHom.ker (fromBase I J)) :=
    Ideal.quotientEquiv (I ⊓ J) (RingHom.ker (fromBase I J))
      (RingEquiv.refl R) (by simp [ker_fromBase I J])
  exact e₀.trans e₁

@[simp]
theorem quotientInfEquivCompatible_mk (r : R) :
    quotientInfEquivCompatible I J (Ideal.Quotient.mk (I ⊓ J) r) =
      fromBase I J r := by
  ext <;> rfl

/-- When the two component ideals intersect trivially, the global base ring
itself is the compatible-pair equalizer. -/
noncomputable def baseEquivCompatible (hIJ : I ⊓ J = ⊥) :
    R ≃+* Compatible I J :=
  (RingEquiv.quotientBot R).symm.trans
    ((Ideal.quotientEquivAlgOfEq ℤ hIJ.symm).toRingEquiv.trans
      (quotientInfEquivCompatible I J))

@[simp]
theorem baseEquivCompatible_apply (hIJ : I ⊓ J = ⊥) (r : R) :
    baseEquivCompatible I J hIJ r = fromBase I J r := by
  ext <;> rfl

/-! ## Joint injectivity after flat base change -/

/-- The pair of quotient maps, regarded as an `R`-linear map. -/
noncomputable def quotientPairLinear : R →ₗ[R] (R ⧸ I) × (R ⧸ J) where
  toFun r := (Ideal.Quotient.mk I r, Ideal.Quotient.mk J r)
  map_add' _ _ := by ext <;> simp
  map_smul' r x := by ext <;> simp [Algebra.smul_def]

/-- The left overlap restriction as an `R`-linear map. -/
noncomputable def leftToOverlapLinear : (R ⧸ I) →ₗ[R] (R ⧸ I ⊔ J) where
  toFun := leftToOverlap I J
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- The right overlap restriction as an `R`-linear map. -/
noncomputable def rightToOverlapLinear : (R ⧸ J) →ₗ[R] (R ⧸ I ⊔ J) where
  toFun := rightToOverlap I J
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- Difference of the two restrictions to the overlap quotient. -/
noncomputable def quotientDifferenceLinear :
    ((R ⧸ I) × (R ⧸ J)) →ₗ[R] (R ⧸ I ⊔ J) :=
  (leftToOverlapLinear I J).comp (LinearMap.fst R (R ⧸ I) (R ⧸ J)) -
    (rightToOverlapLinear I J).comp (LinearMap.snd R (R ⧸ I) (R ⧸ J))

/-- The elementary two-quotient Mayer--Vietoris sequence is exact in the
middle. -/
theorem quotientPair_difference_exact :
    Function.Exact (quotientPairLinear I J) (quotientDifferenceLinear I J) := by
  rw [LinearMap.exact_iff]
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    change leftToOverlap I J x.1 - rightToOverlap I J x.2 = 0 at hx
    have hcompat : leftToOverlap I J x.1 = rightToOverlap I J x.2 :=
      sub_eq_zero.mp hx
    obtain ⟨r, hr⟩ := fromBase_surjective I J ⟨x, hcompat⟩
    rw [LinearMap.mem_range]
    refine ⟨r, ?_⟩
    exact congrArg Subtype.val hr
  · intro hx
    rw [LinearMap.mem_range] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [LinearMap.mem_ker]
    change leftToOverlap I J (Ideal.Quotient.mk I r) -
      rightToOverlap I J (Ideal.Quotient.mk J r) = 0
    simp

/-- If the component ideals intersect trivially, their pair of quotient maps
is injective. -/
theorem quotientPairLinear_injective (hIJ : I ⊓ J = ⊥) :
    Function.Injective (quotientPairLinear I J) := by
  intro a b hab
  apply sub_eq_zero.mp
  have hI : a - b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <| by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Prod.fst hab)
  have hJ : a - b ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp <| by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Prod.snd hab)
  have hab' : a - b ∈ I ⊓ J := ⟨hI, hJ⟩
  rw [hIJ] at hab'
  exact hab'

variable (M : Type v) [AddCommGroup M] [Module R M]

/-- Simultaneous base change of an `R`-module to the two component
quotients. -/
noncomputable def flatComponentPair :
    M →ₗ[R] ((R ⧸ I) ⊗[R] M) × ((R ⧸ J) ⊗[R] M) :=
  (TensorProduct.prodLeft R R (R ⧸ I) (R ⧸ J) M).toLinearMap.comp
    ((quotientPairLinear I J).rTensor M |>.comp
      (TensorProduct.lid R M).symm.toLinearMap)

@[simp]
theorem flatComponentPair_apply (m : M) :
    flatComponentPair I J M m =
      ((Ideal.Quotient.mk I 1) ⊗ₜ[R] m,
        (Ideal.Quotient.mk J 1) ⊗ₜ[R] m) := by
  simp [flatComponentPair, quotientPairLinear]

/-- Flatness makes restriction to an exhaustive pair of closed components
jointly injective.  This is the module-theoretic uniqueness input needed for
the tensor square in the two-chart P2 descent. -/
theorem flatComponentPair_injective [Module.Flat R M] (hIJ : I ⊓ J = ⊥) :
    Function.Injective (flatComponentPair I J M) := by
  exact (TensorProduct.prodLeft R R (R ⧸ I) (R ⧸ J) M).injective.comp
    ((Module.Flat.rTensor_preserves_injective_linearMap
      (quotientPairLinear I J) (quotientPairLinear_injective I J hIJ)).comp
        (TensorProduct.lid R M).symm.injective)

theorem quotientDifference_rTensor_eq (z : ((R ⧸ I) × (R ⧸ J)) ⊗[R] M) :
    ((quotientDifferenceLinear I J).rTensor M) z =
      ((leftToOverlapLinear I J).rTensor M)
          ((TensorProduct.prodLeft R R (R ⧸ I) (R ⧸ J) M z).1) -
        ((rightToOverlapLinear I J).rTensor M)
          ((TensorProduct.prodLeft R R (R ⧸ I) (R ⧸ J) M z).2) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p m =>
      rcases p with ⟨a, b⟩
      change (leftToOverlap I J a - rightToOverlap I J b) ⊗ₜ[R] m =
        leftToOverlap I J a ⊗ₜ[R] m - rightToOverlap I J b ⊗ₜ[R] m
      exact TensorProduct.sub_tmul _ _ _
  | add x y hx hy => simp [hx, hy, sub_add_sub_comm]

/-- Flatness also gives the existence half of two-component patching: every
pair of quotient tensors whose overlap restrictions agree comes from a
global element. -/
theorem flatComponentPair_surjective_of_compatible [Module.Flat R M]
    (x : (R ⧸ I) ⊗[R] M) (y : (R ⧸ J) ⊗[R] M)
    (hxy : ((leftToOverlapLinear I J).rTensor M) x =
      ((rightToOverlapLinear I J).rTensor M) y) :
    ∃ m : M, flatComponentPair I J M m = (x, y) := by
  let pair : ((R ⧸ I) × (R ⧸ J)) ⊗[R] M :=
    (TensorProduct.prodLeft R R (R ⧸ I) (R ⧸ J) M).symm (x, y)
  have hpair : (quotientDifferenceLinear I J).rTensor M pair = 0 := by
    rw [quotientDifference_rTensor_eq]
    rw [show TensorProduct.prodLeft R R (R ⧸ I) (R ⧸ J) M pair = (x, y) from
      (TensorProduct.prodLeft R R (R ⧸ I) (R ⧸ J) M).apply_symm_apply (x, y)]
    change ((leftToOverlapLinear I J).rTensor M) x -
      ((rightToOverlapLinear I J).rTensor M) y = 0
    exact sub_eq_zero.mpr hxy
  have hexact := Module.Flat.rTensor_exact M (quotientPair_difference_exact I J)
  have hmem : pair ∈ LinearMap.ker ((quotientDifferenceLinear I J).rTensor M) :=
    hpair
  rw [hexact.linearMap_ker_eq] at hmem
  obtain ⟨t, ht⟩ := hmem
  refine ⟨TensorProduct.lid R M t, ?_⟩
  rw [flatComponentPair]
  change (TensorProduct.prodLeft R R (R ⧸ I) (R ⧸ J) M)
      ((quotientPairLinear I J).rTensor M
        ((TensorProduct.lid R M).symm (TensorProduct.lid R M t))) = (x, y)
  rw [(TensorProduct.lid R M).symm_apply_apply, ht]
  exact (TensorProduct.prodLeft R R (R ⧸ I) (R ⧸ J) M).apply_symm_apply (x, y)

end TwoIdealQuotientEqualizer

end VasiuICM
