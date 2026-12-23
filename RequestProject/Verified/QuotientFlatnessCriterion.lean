import Mathlib

/-!
# A flatness criterion for quotients of a flat module

Let `N` be a flat `R`-module and `P ⊆ N` an `R`-submodule.  The quotient `N ⧸ P`
is flat over `R` exactly when

```
P ⊓ (𝔞 • ⊤) ≤ 𝔞 • P
```

for every finitely generated ideal `𝔞` of `R`; that is, when every element of `P`
that lies in `𝔞 N` already lies in `𝔞 P`.  (The reverse inclusion `𝔞 • P ≤ P ⊓ 𝔞 • ⊤`
is automatic.)  This is the module form of the classical criterion
`I ∩ 𝔞A = 𝔞I` for flatness of `A ⧸ I` over the base.

The proof runs through the multiplication map `𝔞 ⊗[R] M → M`, whose injectivity for
finitely generated `𝔞` is Mathlib's characterisation of flatness, together with right
exactness of `𝔞 ⊗ -`.

Main results:

* `VasiuICM.idealTensorSmul` — the multiplication map `𝔞 ⊗[R] M → M`;
* `VasiuICM.flat_iff_idealTensorSmul_injective` — flatness in terms of it;
* `VasiuICM.flat_quotient_iff_inf_smul_le` — the criterion;
* `VasiuICM.flat_quotient_of_inf_smul_le`, `VasiuICM.inf_smul_le_of_flat_quotient` — the
  two directions separately.
-/

open TensorProduct

namespace VasiuICM

universe u v

variable {R : Type u} [CommRing R]

section MulMap

variable (𝔞 : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]

/-- The multiplication map `𝔞 ⊗[R] M → M`, `a ⊗ m ↦ a • m`. -/
noncomputable def idealTensorSmul : 𝔞 ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ LinearMap.rTensor M 𝔞.subtype

@[simp]
theorem idealTensorSmul_tmul (a : 𝔞) (m : M) :
    idealTensorSmul 𝔞 M (a ⊗ₜ[R] m) = (a : R) • m := rfl

/-- Injectivity of the multiplication map is injectivity of `rTensor M 𝔞.subtype`. -/
theorem idealTensorSmul_injective_iff :
    Function.Injective (idealTensorSmul 𝔞 M) ↔
      Function.Injective (LinearMap.rTensor M 𝔞.subtype) := by
  constructor
  · intro h x y hxy
    exact h (by simp [idealTensorSmul, hxy])
  · intro h x y hxy
    apply h
    have : (TensorProduct.lid R M) (LinearMap.rTensor M 𝔞.subtype x) =
        (TensorProduct.lid R M) (LinearMap.rTensor M 𝔞.subtype y) := hxy
    exact (TensorProduct.lid R M).injective this

/-- Flatness of `M` in terms of the multiplication maps `𝔞 ⊗[R] M → M`. -/
theorem flat_iff_idealTensorSmul_injective :
    Module.Flat R M ↔ ∀ 𝔞 : Ideal R, 𝔞.FG → Function.Injective (idealTensorSmul 𝔞 M) := by
  rw [Module.Flat.iff_rTensor_injective]
  exact ⟨fun h 𝔞 h𝔞 => (idealTensorSmul_injective_iff 𝔞 M).2 (h h𝔞),
    fun h 𝔞 h𝔞 => (idealTensorSmul_injective_iff 𝔞 M).1 (h 𝔞 h𝔞)⟩

variable {M}

/-- The range of the multiplication map is `𝔞 • ⊤`. -/
theorem range_idealTensorSmul :
    LinearMap.range (idealTensorSmul 𝔞 M) = 𝔞 • (⊤ : Submodule R M) := by
  apply le_antisymm
  · rintro x ⟨u, rfl⟩
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => exact Submodule.smul_mem_smul a.2 Submodule.mem_top
    | add u₁ u₂ h₁ h₂ => simpa using! Submodule.add_mem _ h₁ h₂
  · refine Submodule.smul_le.2 fun a ha m _ => ⟨(⟨a, ha⟩ : 𝔞) ⊗ₜ[R] m, rfl⟩

end MulMap

section Naturality

variable (𝔞 : Ideal R) {M : Type v} {M' : Type v}
variable [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- The multiplication maps are natural in the module. -/
theorem idealTensorSmul_comp_lTensor (f : M →ₗ[R] M') :
    (idealTensorSmul 𝔞 M') ∘ₗ (LinearMap.lTensor 𝔞 f) = f ∘ₗ (idealTensorSmul 𝔞 M) := by
  ext a m
  simp

theorem idealTensorSmul_lTensor_apply (f : M →ₗ[R] M') (u : 𝔞 ⊗[R] M) :
    idealTensorSmul 𝔞 M' (LinearMap.lTensor 𝔞 f u) = f (idealTensorSmul 𝔞 M u) :=
  congrArg (fun g => g u) (idealTensorSmul_comp_lTensor 𝔞 f)

end Naturality

section Criterion

variable {N : Type v} [AddCommGroup N] [Module R N] (P : Submodule R N)

/-- The image in `N` of the multiplication map of the submodule is `𝔞 • P`. -/
theorem range_idealTensorSmul_subtype (𝔞 : Ideal R) :
    LinearMap.range
        ((idealTensorSmul 𝔞 N) ∘ₗ (LinearMap.lTensor 𝔞 P.subtype)) = 𝔞 • P := by
  apply le_antisymm
  · rintro x ⟨u, rfl⟩
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a p =>
        simpa using! Submodule.smul_mem_smul a.2 p.2
    | add u₁ u₂ h₁ h₂ =>
        simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢
        exact Submodule.add_mem _ h₁ h₂
  · refine Submodule.smul_le.2 fun a ha p hp => ⟨(⟨a, ha⟩ : 𝔞) ⊗ₜ[R] (⟨p, hp⟩ : P), by simp⟩

/-- **Necessity.** If the quotient by `P` is flat, then every element of `P` lying in
`𝔞 N` lies in `𝔞 P`, for every finitely generated ideal `𝔞`. -/
theorem inf_smul_le_of_flat_quotient [Module.Flat R N] [Module.Flat R (N ⧸ P)]
    (𝔞 : Ideal R) :
    P ⊓ (𝔞 • (⊤ : Submodule R N)) ≤ 𝔞 • P := by
  rintro x ⟨hxP, hx𝔞⟩
  obtain ⟨u, hu⟩ : x ∈ LinearMap.range (idealTensorSmul 𝔞 N) := by
    rw [range_idealTensorSmul]; exact hx𝔞
  have hinj : Function.Injective (idealTensorSmul 𝔞 (N ⧸ P)) := by
    rw [Module.Flat.iff_rTensor_injective'] at *
    exact (idealTensorSmul_injective_iff 𝔞 (N ⧸ P)).2 (by
      exact ‹∀ I : Ideal R, Function.Injective (LinearMap.rTensor (N ⧸ P) (Submodule.subtype I))› 𝔞)
  have htzero : LinearMap.lTensor 𝔞 P.mkQ u = 0 := by
    apply hinj
    rw [idealTensorSmul_lTensor_apply, hu, map_zero]
    exact (Submodule.Quotient.mk_eq_zero P).2 hxP
  have hex : Function.Exact (LinearMap.lTensor 𝔞 P.subtype) (LinearMap.lTensor 𝔞 P.mkQ) :=
    lTensor_exact (𝔞) (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective
  obtain ⟨u', hu'⟩ := (hex u).1 htzero
  rw [← range_idealTensorSmul_subtype P 𝔞]
  exact ⟨u', by simp [hu', hu]⟩

/-- **Sufficiency.** If every element of `P` lying in `𝔞 N` lies in `𝔞 P` for every
finitely generated ideal `𝔞`, then the quotient by `P` is flat. -/
theorem flat_quotient_of_inf_smul_le [Module.Flat R N]
    (h : ∀ 𝔞 : Ideal R, 𝔞.FG → P ⊓ (𝔞 • (⊤ : Submodule R N)) ≤ 𝔞 • P) :
    Module.Flat R (N ⧸ P) := by
  rw [flat_iff_idealTensorSmul_injective]
  intro 𝔞 h𝔞
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨u, rfl⟩ :=
    LinearMap.lTensor_surjective 𝔞 P.mkQ_surjective t
  set x := idealTensorSmul 𝔞 N u with hx
  have hxP : x ∈ P := by
    have : P.mkQ x = 0 := by rw [← idealTensorSmul_lTensor_apply]; exact ht
    exact (Submodule.Quotient.mk_eq_zero P).1 this
  have hx𝔞 : x ∈ 𝔞 • (⊤ : Submodule R N) := by
    rw [← range_idealTensorSmul]; exact ⟨u, rfl⟩
  have hmem : x ∈ 𝔞 • P := h 𝔞 h𝔞 ⟨hxP, hx𝔞⟩
  rw [← range_idealTensorSmul_subtype P 𝔞] at hmem
  obtain ⟨u', hu'⟩ := hmem
  have hNinj : Function.Injective (idealTensorSmul 𝔞 N) := by
    rw [flat_iff_idealTensorSmul_injective] at *
    exact ‹∀ 𝔟 : Ideal R, 𝔟.FG → Function.Injective (idealTensorSmul 𝔟 N)› 𝔞 h𝔞
  have hueq : LinearMap.lTensor 𝔞 P.subtype u' = u := by
    apply hNinj
    rw [idealTensorSmul_lTensor_apply]
    rw [LinearMap.comp_apply, idealTensorSmul_lTensor_apply] at hu'
    simpa [hx] using! hu'
  rw [← hueq, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have : P.mkQ ∘ₗ P.subtype = 0 := by ext p; simp
  rw [this, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- **The criterion.**  For a flat module `N` and a submodule `P`, the quotient `N ⧸ P`
is flat over `R` if and only if `P ∩ 𝔞 N = 𝔞 P` for every finitely generated ideal
`𝔞` of `R`. -/
theorem flat_quotient_iff_inf_smul_le [Module.Flat R N] :
    Module.Flat R (N ⧸ P) ↔
      ∀ 𝔞 : Ideal R, 𝔞.FG → P ⊓ (𝔞 • (⊤ : Submodule R N)) ≤ 𝔞 • P := by
  refine ⟨fun _ 𝔞 _ => inf_smul_le_of_flat_quotient P 𝔞, flat_quotient_of_inf_smul_le P⟩

/-- The reverse inclusion always holds, so the criterion is genuinely an equality
`P ∩ 𝔞 N = 𝔞 P`. -/
theorem smul_le_inf_smul (𝔞 : Ideal R) :
    𝔞 • P ≤ P ⊓ (𝔞 • (⊤ : Submodule R N)) :=
  le_inf (Submodule.smul_le_right) (Submodule.smul_mono le_rfl le_top)

/-- The equality form of the criterion. -/
theorem flat_quotient_iff_inf_smul_eq [Module.Flat R N] :
    Module.Flat R (N ⧸ P) ↔
      ∀ 𝔞 : Ideal R, 𝔞.FG → P ⊓ (𝔞 • (⊤ : Submodule R N)) = 𝔞 • P := by
  rw [flat_quotient_iff_inf_smul_le]
  exact ⟨fun h 𝔞 h𝔞 => le_antisymm (h 𝔞 h𝔞) (smul_le_inf_smul P 𝔞),
    fun h 𝔞 h𝔞 => (h 𝔞 h𝔞).le⟩

end Criterion

end VasiuICM
