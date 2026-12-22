import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Finiteness.Ideal

/-! OWN compatibility proof against pinned Mathlib 8f9d9cff (Lean 4.28).
No newer Mathlib source, donor code, or dependency changes. Focused compatibility source.
The key kernel lift uses a shifted Cauchy representative; it does not invoke
Noetherian exactness (which would be circular for the intended descent gate). -/
noncomputable section
open Submodule
namespace VasiuICM.PinnedCompletion
variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The I-adic filtration on the ideal I^n is the shifted power filtration
inside R. This is an equality of actual submodule images. -/
theorem map_power_subtype_smul (n k : ℕ) :
    Submodule.map (I ^ n).subtype (I ^ k • (⊤ : Submodule R ↥(I ^ n))) =
      I ^ (n + k) := by
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype,
    Ideal.smul_eq_mul, ← pow_add, Nat.add_comm]

/-- A kernel element lifts to the completion of the ORIGINAL ideal I^n.
This statement does not require finite generation or Noetherianness. -/
theorem exists_power_completion_preimage (n : ℕ) (x : AdicCompletion I R)
    (hx : AdicCompletion.eval I R n x = 0) :
    ∃ y : AdicCompletion I ↥(I ^ n), AdicCompletion.map I (I ^ n).subtype y = x := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
  have han : Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule R R)) (a n) = 0 := hx
  have hamem (k : ℕ) : a (n + k) ∈ I ^ n := by
    have hz : Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule R R))
        (a (n+k)) = 0 :=
      (AdicCompletion.AdicCauchySequence.mk_eq_mk (Nat.le_add_right n k) a).trans han
    have hm := (Submodule.Quotient.mk_eq_zero _).mp hz
    simpa using! hm
  let b : AdicCompletion.AdicCauchySequence I ↥(I ^ n) :=
    ⟨fun k => ⟨a (n+k), hamem k⟩, by
      intro k l hkl
      apply SModEq.sub_mem.mpr
      rw [← Submodule.comap_map_eq_of_injective (I ^ n).subtype_injective
        (I ^ k • (⊤ : Submodule R ↥(I ^ n)))]
      change a (n+k) - a (n+l) ∈
        Submodule.map (I ^ n).subtype (I ^ k • (⊤ : Submodule R ↥(I ^ n)))
      rw [map_power_subtype_smul]
      have hd := SModEq.sub_mem.mp (a.property (Nat.add_le_add_left hkl n))
      simpa using! hd⟩
  refine ⟨AdicCompletion.mk I ↥(I ^ n) b, ?_⟩
  rw [AdicCompletion.map_mk]
  apply AdicCompletion.ext
  intro k
  change Submodule.Quotient.mk (p := (I ^ k • ⊤ : Submodule R R)) (a (n+k)) =
    Submodule.Quotient.mk (p := (I ^ k • ⊤ : Submodule R R)) (a k)
  exact AdicCompletion.AdicCauchySequence.mk_eq_mk (Nat.le_add_left k n) a

/-- Finite generation is used only here, via the pinned surjective tensor
presentation of the completion of the ORIGINAL finite ideal module. -/
theorem power_completion_image_mem (hI : I.FG) (n : ℕ)
    (y : AdicCompletion I ↥(I ^ n)) :
    AdicCompletion.map I (I ^ n).subtype y ∈
      I ^ n • (⊤ : Submodule R (AdicCompletion I R)) := by
  letI : Module.Finite R ↥(I ^ n) := Module.Finite.iff_fg.mpr hI.pow
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I ↥(I ^ n) y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a r =>
      rw [AdicCompletion.ofTensorProduct_tmul, map_smul, AdicCompletion.map_of]
      change a * algebraMap R (AdicCompletion I R) (r : R) ∈ _
      have hm := Submodule.smul_mem_smul r.property
        (show a ∈ (⊤ : Submodule R (AdicCompletion I R)) from trivial)
      simpa only [Algebra.smul_def, mul_comm] using! hm
  | add a b ha hb =>
      simpa only [map_add] using! Submodule.add_mem
        (I ^ n • (⊤ : Submodule R (AdicCompletion I R))) ha hb

/-- Exact kernel of the actual nth evaluation, with only FG(I). -/
theorem ker_eval_eq_power_smul (hI : I.FG) (n : ℕ) :
    LinearMap.ker (AdicCompletion.eval I R n) =
      I ^ n • (⊤ : Submodule R (AdicCompletion I R)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := exists_power_completion_preimage I n x hx
    exact power_completion_image_mem I hI n y
  · apply Submodule.smul_le.mpr
    intro r hr x _
    change AdicCompletion.eval I R n (r • x) = 0
    rw [map_smul]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective
      (I ^ n • ⊤ : Submodule R R) (AdicCompletion.eval I R n x)
    rw [← ha, ← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    simpa using! (I ^ n).mul_mem_right a hr

#print axioms exists_power_completion_preimage
#print axioms ker_eval_eq_power_smul
end VasiuICM.PinnedCompletion
