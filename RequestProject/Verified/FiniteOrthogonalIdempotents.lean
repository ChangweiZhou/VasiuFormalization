import RequestProject.Verified.SeparatedSpectrumProjectors

/-!
# Finite decompositions from orthogonal idempotents

This reusable module packages the algebraic summation argument used for the
common integral character refinement in Vasiu, Addenda and Errata §AE.3.
-/

namespace VasiuICM

open scoped BigOperators

universe uR uM uI

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {ι : Type uI} [Fintype ι] [DecidableEq ι]

/-- **Finite orthogonal-idempotent decomposition used in the common-refinement
step of AE.3.**  Pairwise orthogonal idempotents summing to the identity split
the module as the product of their ranges. -/
noncomputable def finiteOrthogonalIdempotentDecomposition
    (P : ι → Module.End R M)
    (hsq : ∀ i, P i ^ 2 = P i)
    (horth : ∀ {i j}, i ≠ j → P i * P j = 0)
    (hsum : ∑ i, P i = 1) :
    ((i : ι) → LinearMap.range (P i)) ≃ₗ[R] M := by
  -- Define the backward map: m ↦ (P i m)_i
  let hback : M →ₗ[R] ((i : ι) → LinearMap.range (P i)) :=
    { toFun := fun m i => ⟨P i m, m, rfl⟩
      map_add' := fun m1 m2 => by ext i; simp
      map_smul' := fun r m => by ext i; simp }
  -- Define the forward map: (f i)_i ↦ ∑ i, f i
  let hforward : ((i : ι) → LinearMap.range (P i)) →ₗ[R] M :=
  { toFun := fun f => ∑ i, (f i : M)
    map_add' := fun f g => by simp [Finset.sum_add_distrib]
    map_smul' := fun r f => by simp [Finset.smul_sum] }
  -- Show they are inverses
  have hcomp1 : hforward.comp hback = LinearMap.id := by
    apply LinearMap.ext
    intro m
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change ∑ i, P i m = m
    rw [← LinearMap.sum_apply, hsum]
    simp
  -- hcomp2: hback.comp hforward = id
  have hcomp2 : hback.comp hforward = LinearMap.id := by
    apply LinearMap.ext
    intro f
    ext i
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    -- Need to show: P i (∑ j, f j) = f i
    -- We need: P i (∑ j, f j) = f i
    -- Since f j ∈ range (P j), we have P i (f j) = if i = j then f j else 0
    have key : ∀ j, P i (f j : M) = if j = i then f i else 0 := by
      intro j
      have hj : (f j : M) ∈ LinearMap.range (P j) := (f j).property
      rw [LinearMap.mem_range] at hj
      obtain ⟨x, hx⟩ := hj
      rw [← hx]
      by_cases hij : j = i
      · rw [hij] at hx ⊢
        rw [hx]
        simp only [↓reduceIte]
        rw [← hx]
        have := hsq i
        rw [pow_two] at this
        change (P i * P i) x = (P i) x
        rw [this]
      · simp only [hij, ↓reduceIte]
        have horth' := horth (Ne.symm hij)
        change (P i * P j) x = 0
        rw [horth']
        rfl
    show P i (∑ j, (f j : M)) = f i
    rw [map_sum]
    simp_rw [key]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])]
    simp
    intro h; exact False.elim (h (Finset.mem_univ i))
  exact {
    toFun := hforward
    map_add' := hforward.map_add
    map_smul' := hforward.map_smul
    invFun := hback
    left_inv := fun f => by
      have h := hcomp2
      simp [LinearMap.ext_iff] at h
      exact h f
    right_inv := fun m => by
      have h := hcomp1
      simp [LinearMap.ext_iff] at h
      exact h m
  }

end VasiuICM

#print axioms VasiuICM.finiteOrthogonalIdempotentDecomposition
