import RequestProject.Concrete.AdelicLevel
import RequestProject.Vasiu.ValuationUnitDifferenceSelector

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Actual finite-adele idempotent patching for U−V=1. The selected denominator
is an adelic unit and its constructed inverse is integral at EVERY finite place.
Neither original denominator is asserted to be globally invertible. -/
noncomputable section
open scoped WithZero
open IsDedekindDomain Filter
namespace VasiuICM.FiniteAdeleUnitDifferenceSelector
open ValuationUnitDifferenceSelector

 def selected (U V : RationalFiniteAdeleRing) : RationalFiniteAdeleRing :=
  ⟨fun v => select (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (U v) (V v),by
    filter_upwards [U.2,V.2] with v hU hV
    classical
    dsimp only [select]
    split_ifs
    · exact hU
    · exact hV⟩

 def selectorIdempotent (U : RationalFiniteAdeleRing) : RationalFiniteAdeleRing :=
  ⟨fun v => if 1 ≤ (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (U v) then 1 else 0,by
    apply Filter.Eventually.of_forall
    intro v
    classical
    dsimp only
    split_ifs
    · exact (v.adicCompletionIntegers ℚ).one_mem
    · exact (v.adicCompletionIntegers ℚ).zero_mem⟩

 theorem selectorIdempotent_mul_self (U : RationalFiniteAdeleRing) :
    selectorIdempotent U * selectorIdempotent U = selectorIdempotent U := by
  apply IsDedekindDomain.FiniteAdeleRing.ext
  intro v
  change (selectorIdempotent U v)*(selectorIdempotent U v) = selectorIdempotent U v
  change (if 1 ≤ (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (U v) then (1 : v.adicCompletion ℚ) else 0) *
    (if 1 ≤ (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (U v) then (1 : v.adicCompletion ℚ) else 0) =
    (if 1 ≤ (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (U v) then (1 : v.adicCompletion ℚ) else 0)
  split_ifs <;> simp

 theorem selected_eq_patch (U V : RationalFiniteAdeleRing) :
    selected U V = selectorIdempotent U * U + (1-selectorIdempotent U)*V := by
  apply IsDedekindDomain.FiniteAdeleRing.ext
  intro v
  change select (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (U v) (V v) =
    (if 1 ≤ (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (U v) then 1 else 0)*U v +
    (1-(if 1 ≤ (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (U v) then 1 else 0))*V v
  dsimp only [select]
  split_ifs <;> simp

 theorem selected_ne_zero_at (U V : RationalFiniteAdeleRing) (h : U-V=1)
    (v : HeightOneSpectrum ℤ) : selected U V v ≠ 0 :=
  select_ne_zero _ _ _ (congrArg (fun a : RationalFiniteAdeleRing => a v) h)

 theorem selected_inverse_integral_at (U V : RationalFiniteAdeleRing) (h : U-V=1)
    (v : HeightOneSpectrum ℤ) : (selected U V v)⁻¹ ∈ v.adicCompletionIntegers ℚ := by
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
  exact select_inverse_valuation_le_one _ _ _
    (congrArg (fun a : RationalFiniteAdeleRing => a v) h)

 def selectedInverse (U V : RationalFiniteAdeleRing) (h : U-V=1) : RationalFiniteAdeleRing :=
  ⟨fun v => (selected U V v)⁻¹,Filter.Eventually.of_forall (selected_inverse_integral_at U V h)⟩

 def selectedUnit (U V : RationalFiniteAdeleRing) (h : U-V=1) : RationalFiniteAdeleRingˣ where
  val := selected U V
  inv := selectedInverse U V h
  val_inv := by
    apply IsDedekindDomain.FiniteAdeleRing.ext
    intro v
    exact mul_inv_cancel₀ (selected_ne_zero_at U V h v)
  inv_val := by
    apply IsDedekindDomain.FiniteAdeleRing.ext
    intro v
    exact inv_mul_cancel₀ (selected_ne_zero_at U V h v)

 theorem selectedUnit_inverse_integral_at (U V : RationalFiniteAdeleRing) (h : U-V=1)
    (v : HeightOneSpectrum ℤ) : (selectedUnit U V h).inv v ∈ v.adicCompletionIntegers ℚ :=
  selected_inverse_integral_at U V h v

end VasiuICM.FiniteAdeleUnitDifferenceSelector
#print axioms VasiuICM.FiniteAdeleUnitDifferenceSelector.selectedUnit
#print axioms VasiuICM.FiniteAdeleUnitDifferenceSelector.selectedUnit_inverse_integral_at
