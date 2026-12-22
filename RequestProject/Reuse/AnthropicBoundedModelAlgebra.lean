/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Adapted from anthropics/fermats-last-theorem at commit
6e837e75355538c7f80bab5b956861e86c4eacc2.
Source: P2M/Sol/S_NeronModelInfra_exists_modelFamily_finite_catchesIndexOnePoints_of_isProper.lean.
Modified 2026-10-09: split algebra, model-family definitions, and geometric
assembly; narrow imports, remove P2M packaging, and reuse existing carriers.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE,NOS_BOUNDED_MODELS.md}.
-/
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
universe u
namespace NeronModelInfra.BoundedModels
open scoped nonZeroDivisors

section Algebra

variable {R : Type u} [CommRing R] [IsDomain R]
variable {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
variable {A : Type u} [CommRing A] [Algebra K A] [Algebra R A] [IsScalarTower R K A]

def model (s : Set A) (c : R) : Subalgebra R A :=
  Algebra.adjoin R ((fun g => algebraMap R A c * g) '' s)

omit [IsDomain R] in
theorem model_fg {s : Set A} (hs : s.Finite) (c : R) : (model s c).FG :=
  Subalgebra.fg_def.mpr ⟨_, hs.image _, rfl⟩

omit [IsDomain R] in
theorem finiteType_model {s : Set A} (hs : s.Finite) (c : R) : Algebra.FiniteType R (model s c) :=
  (Subalgebra.fg_iff_finiteType _).mp (model_fg hs c)

omit [IsDomain R] in
theorem mul_mem_model {s : Set A} (c : R) {g : A} (hg : g ∈ s) : algebraMap R A c * g ∈ model s c :=
  Algebra.subset_adjoin ⟨g, hg, rfl⟩

omit [IsDomain R] [IsFractionRing R K] in
theorem algebraMap_isUnit_of_ne_zero [FaithfulSMul R K] {r : R} (hr : r ≠ 0) : IsUnit (algebraMap R A r) := by
  rw [IsScalarTower.algebraMap_apply R K A]
  exact ((FaithfulSMul.algebraMap_injective R K).ne_iff' (map_zero _) |>.mpr hr).isUnit.map _

theorem exists_mul_mem_model {s : Set A} (hs : Algebra.adjoin K s = ⊤) {c : R} (hc : c ≠ 0) (z : A) :
    ∃ r : R, r ≠ 0 ∧ algebraMap R A r * z ∈ model s c := by
  have hz : z ∈ Algebra.adjoin K s := by rw [hs]; exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨c, hc, mul_mem_model c hx⟩
  | algebraMap k =>
    obtain ⟨n, d, hd0, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    refine ⟨d, nonZeroDivisors.ne_zero hd0, ?_⟩
    by_cases hd : algebraMap R K d = 0
    · exact absurd hd (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd0)
    · have : algebraMap R A d * algebraMap K A (algebraMap R K n / algebraMap R K d) = algebraMap R A n := by
        rw [IsScalarTower.algebraMap_apply R K A, IsScalarTower.algebraMap_apply R K A, ← map_mul,
          mul_div_cancel₀ _ hd]
      rw [this]
      exact Subalgebra.algebraMap_mem _ n
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨t, ht, hy⟩ := hy
    refine ⟨r * t, mul_ne_zero hr ht, ?_⟩
    have : algebraMap R A (r * t) * (x + y) =
        algebraMap R A t * (algebraMap R A r * x) + algebraMap R A r * (algebraMap R A t * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ t) hx)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨t, ht, hy⟩ := hy
    refine ⟨r * t, mul_ne_zero hr ht, ?_⟩
    have : algebraMap R A (r * t) * (x * y) = (algebraMap R A r * x) * (algebraMap R A t * y) := by
      rw [map_mul]; ring
    rw [this]
    exact Subalgebra.mul_mem _ hx hy

theorem isLocalization_model {s : Set A} (hs : Algebra.adjoin K s = ⊤) {c : R} (hc : c ≠ 0) :
    IsLocalization ((nonZeroDivisors R).map (algebraMap R (model s c))) A where
  map_units := by
    rintro ⟨_, r, hr, rfl⟩
    change IsUnit (algebraMap (model s c) A (algebraMap R (model s c) r))
    rw [← IsScalarTower.algebraMap_apply]
    exact algebraMap_isUnit_of_ne_zero (K := K) (nonZeroDivisors.ne_zero hr)
  surj := by
    intro z
    obtain ⟨r, hr, hz⟩ := exists_mul_mem_model (K := K) hs hc z
    refine ⟨⟨⟨_, hz⟩, ⟨algebraMap R (model s c) r, r, mem_nonZeroDivisors_of_ne_zero hr, rfl⟩⟩, ?_⟩
    change z * algebraMap (model s c) A (algebraMap R (model s c) r) = algebraMap R A r * z
    rw [← IsScalarTower.algebraMap_apply, mul_comm]
  exists_of_eq := by
    intro x y h
    exact ⟨1, by rw [Subtype.ext (show (x : A) = y from h)]⟩

include K in

theorem isTorsionFree_model (s : Set A) (c : R) : Module.IsTorsionFree R (model s c) := by
  have hA : Module.IsTorsionFree R A := by
    refine ⟨fun r hr => ?_⟩
    have hr0 : r ≠ 0 := by rintro rfl; exact not_isRegular_zero hr
    intro x y hxy
    have hu := algebraMap_isUnit_of_ne_zero (K := K) (A := A) hr0
    have : algebraMap R A r * x = algebraMap R A r * y := by simpa [Algebra.smul_def] using! hxy
    exact hu.mul_left_cancel this
  exact Function.Injective.moduleIsTorsionFree (model s c).val Subtype.val_injective (fun _ _ => rfl)

include K in

theorem flat_model [IsDedekindDomain R] (s : Set A) (c : R) : Module.Flat R (model s c) := by
  have := isTorsionFree_model (K := K) s c
  infer_instance

omit [IsDomain R] in

theorem exists_lift_model {s : Set A} (c : R)
    {R' K' : Type u} [CommRing R'] [CommRing K'] [Algebra R R'] [Algebra R' K'] [Algebra R K']
    [IsScalarTower R R' K'] (hinj : Function.Injective (algebraMap R' K'))
    (ψ : A →ₐ[R] K') (hψ : ∀ g ∈ s, ψ (algebraMap R A c * g) ∈ Set.range (algebraMap R' K')) :
    ∃ χ : model s c →ₐ[R] R', ∀ b : model s c, algebraMap R' K' (χ b) = ψ b := by
  let T : Subalgebra R K' := (IsScalarTower.toAlgHom R R' K').range
  have hle : (model s c).map ψ ≤ T := by
    rw [model, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := hψ g hg
    exact ⟨y, hy⟩
  have hmem : ∀ b : model s c, ψ b ∈ Set.range (algebraMap R' K') := by
    intro b
    obtain ⟨y, hy⟩ := hle ⟨b, b.2, rfl⟩
    exact ⟨y, hy⟩
  choose χ hχ using hmem
  refine ⟨{ toFun := χ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ },
    fun b => hχ b⟩
  · apply hinj; rw [hχ]; simp
  · intro x y; apply hinj; rw [hχ, map_mul, hχ, hχ]; simp
  · apply hinj; rw [hχ]; simp
  · intro x y; apply hinj; rw [hχ, map_add, hχ, hχ]; simp
  · intro r; apply hinj; rw [hχ, ← IsScalarTower.algebraMap_apply]; simp

end Algebra
end NeronModelInfra.BoundedModels
