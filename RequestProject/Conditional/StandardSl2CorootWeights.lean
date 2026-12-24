import RequestProject.Verified.Sl2StringSumRecovery

/-!
# Aggregate standard-coroot weights in a supplied integral `sl₂` string sum

This file formalizes the corrected mixed-range invariant used in AE.3.  The
orientation is fixed so that position `r` in a string of dimension `d` has
standard-coroot weight `d - 1 - 2r`.  Individual multiplicity labels remain
part of the supplied basis, but the exported weight submodule is indexed only
by the integer weight and aggregates every copy with that weight.
-/

namespace VasiuICM

universe uR uM uL

variable {R : Type uR} [CommRing R] [Nontrivial R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- **Standard integral `H`-weight enhancement of the supplied based string
sum in corrected AE.3.**  This extends `BasedSl2StringSumData` by the explicit
orientation `d - 1 - 2r` and its actual integral `H` action; it stores no
aggregate submodule or character recovery. -/
structure StandardSl2CorootWeightData where
  strings : BasedSl2StringSumData.{uR, uM, uL} R M
  corootWeight : (σ : strings.Label) → Fin (strings.dimension σ) → ℤ
  corootWeight_formula : ∀ σ r,
    corootWeight σ r = (strings.dimension σ : ℤ) - 1 - 2 * (r.val : ℤ)
  H_action_exact : ∀ σ r,
    strings.H (strings.basis ⟨σ, r⟩) =
      algebraMap ℤ R (corootWeight σ r) • strings.basis ⟨σ, r⟩

namespace StandardSl2CorootWeightData

attribute [instance] BasedSl2StringSumData.labelFintype
  BasedSl2StringSumData.labelDecidableEq

/-- **Elementary standard-string bound used in corrected AE.3.**  The absolute
integer coroot weight at every position is strictly less than twice its string
dimension. -/
theorem corootWeight_natAbs_lt_two_mul_dimension
    (D : StandardSl2CorootWeightData (R := R) (M := M))
    (σ : D.strings.Label) (r : Fin (D.strings.dimension σ)) :
    (D.corootWeight σ r).natAbs < 2 * D.strings.dimension σ := by
  rw [D.corootWeight_formula]
  have hd := D.strings.positiveDimension σ
  have hr := r.isLt
  omega

/-- **Uniform standard-string bound used in the mixed range of corrected
AE.3.**  If all supplied strings have dimension at most `s`, every integral
coroot weight has absolute value at most `2s`. -/
theorem corootWeight_natAbs_le_two_mul_s
    (D : StandardSl2CorootWeightData (R := R) (M := M))
    {s : ℕ} (hdim : ∀ σ, D.strings.dimension σ ≤ s)
    (σ : D.strings.Label) (r : Fin (D.strings.dimension σ)) :
    (D.corootWeight σ r).natAbs ≤ 2 * s := by
  have h := D.corootWeight_natAbs_lt_two_mul_dimension σ r
  have hs := hdim σ
  omega

/-- **Aggregate integral coroot-weight submodule in corrected AE.3.**  It is
the span of every supplied basis position of integer weight `m`, across all
multiplicity labels.  Its public index is only `m`. -/
noncomputable def corootWeightSubmodule
    (D : StandardSl2CorootWeightData (R := R) (M := M)) (m : ℤ) :
    Submodule R M :=
  Submodule.span R (D.strings.basis ''
    {i | D.corootWeight i.1 i.2 = m})

/-- **Explicit basis-filter description of the aggregate coroot-weight
submodule in corrected AE.3.** -/
theorem corootWeightSubmodule_eq_span_basis_filter
    (D : StandardSl2CorootWeightData (R := R) (M := M)) (m : ℤ) :
    D.corootWeightSubmodule m =
      Submodule.span R (D.strings.basis ''
        {i | D.corootWeight i.1 i.2 = m}) := rfl

/-- The finite type of integer standard-coroot weights that actually occur in
the supplied string basis. -/
def OccurringCorootWeight
    (D : StandardSl2CorootWeightData (R := R) (M := M)) :=
  letI := D.strings.labelFintype
  {m : ℤ // m ∈ Finset.univ.image (fun i : Σ σ, Fin (D.strings.dimension σ) =>
    D.corootWeight i.1 i.2)}

noncomputable instance (D : StandardSl2CorootWeightData (R := R) (M := M)) :
    Fintype D.OccurringCorootWeight := by
  classical unfold OccurringCorootWeight
  infer_instance

/-- **Aggregate coroot-weight decomposition for supplied standard strings in
corrected AE.3.**  The source has one factor per occurring integer weight, not
one factor per multiplicity label. -/
noncomputable def corootWeightDecomposition
    (D : StandardSl2CorootWeightData (R := R) (M := M)) :
    ((m : D.OccurringCorootWeight) → D.corootWeightSubmodule m.1) ≃ₗ[R] M := by
  -- Forward map: sum the projections
  let fwd : ((m : D.OccurringCorootWeight) → D.corootWeightSubmodule m.1) →ₗ[R] M := {
    toFun := fun f => ∑ m : D.OccurringCorootWeight, (f m : M)
    map_add' := fun f g => by simp [Finset.sum_add_distrib]
    map_smul' := fun c f => by simp [Finset.smul_sum]
  }
  -- Define the backward map using basis representation
  let b := D.strings.basis
  let inv : M → ((m : D.OccurringCorootWeight) → D.corootWeightSubmodule m.1) := by
    intro x m
    let component : M := ∑ i ∈ (Finset.univ.filter (fun i => D.corootWeight i.1 i.2 = m.val)),
        (b.repr x) i • b i
    refine ⟨component, ?_⟩
    refine Submodule.sum_mem _ fun i hi => ?_
    simp only [Finset.mem_filter] at hi
    rw [corootWeightSubmodule]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi.2, rfl⟩)
  -- Key lemma: repr of element in submodule is supported on indices with that weight
  have h_repr_support : ∀ (m : D.OccurringCorootWeight) (y : ↥(D.corootWeightSubmodule m.val)),
      ∀ i : (Σ σ, Fin (D.strings.dimension σ)), (b.repr (y : M)) i ≠ 0 → D.corootWeight i.1 i.2 = m.val := by
    intro m y i hi
    have hy : (y : M) ∈ Submodule.span R (b '' {i | D.corootWeight i.1 i.2 = m.val}) := y.2
    -- Use Fintype to convert to Finset
    let S : Finset (Σ σ, Fin (D.strings.dimension σ)) := Finset.univ.filter (fun i => D.corootWeight i.1 i.2 = m.val)
    have hS_set : (S : Set (Σ σ, Fin (D.strings.dimension σ))) = {i | D.corootWeight i.1 i.2 = m.val} := by
      ext j; simp [S]
    -- y is a linear combination of basis elements with indices in S
    rw [← hS_set] at hy
    -- hy : y ∈ span R (b '' S)
    -- This means y can be written as a finite linear combination of elements of b '' S
    -- By uniqueness of basis representation, repr y i = 0 for i ∉ S
    -- Prove by contradiction
    by_contra h_not_mem
    push_neg at h_not_mem
    have hi_not_mem : i ∉ S := by simp [S]; exact h_not_mem
    -- Use that y ∈ span R (b '' S) implies repr y is supported on S
    have h_supp : ∀ x : M, x ∈ Submodule.span R (b '' S) →
        ∀ k : (Σ σ, Fin (D.strings.dimension σ)), (b.repr x) k ≠ 0 → k ∈ S := by
      intro x x_in_span k hk
      induction x_in_span using Submodule.span_induction with
      | mem x hx =>
        rw [Set.mem_image] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        by_cases h : k = j
        · subst h; exact hj
        · simp_all [Module.Basis.repr_self]
      | zero => simp at hk
      | add x1 x2 _ _ ih1 ih2 =>
        have : b.repr (x1 + x2) k = b.repr x1 k + b.repr x2 k := by simp [Finsupp.add_apply]
        rw [this] at hk
        by_contra h_not_mem
        have h1 : b.repr x1 k = 0 := by by_contra h1; exact h_not_mem (ih1 h1)
        have h2 : b.repr x2 k = 0 := by by_contra h2; exact h_not_mem (ih2 h2)
        simp [h1, h2] at hk
      | smul c x _ ih =>
        have : b.repr (c • x) k = c • b.repr x k := by simp [Finsupp.smul_apply]
        rw [this] at hk
        by_contra h_not_mem
        have h : b.repr x k = 0 := by by_contra h'; exact h_not_mem (ih h')
        simp [h] at hk
    exact hi_not_mem (h_supp (y : M) hy i hi)

  -- Key lemma: inv is a left inverse of fwd
  have h_inv_left : ∀ f : (m : D.OccurringCorootWeight) → D.corootWeightSubmodule m.1,
      inv (fwd f) = f := by
    intro f
    funext m
    -- fwd f = ∑ m', f m'
    -- inv x m = ∑ i ∈ filter(weight=m), (b.repr x) i • b i
    -- We need to show: inv (∑ m', f m') m = f m
    -- Since f m ∈ corootWeightSubmodule m.1, by h_repr_support, repr (f m) i ≠ 0 implies weight i = m
    -- So the sum over filter(weight=m) equals the full sum repr (f m) • b
    have h_expand : (f m : M) = ∑ i, (b.repr (f m)) i • b i := (b.sum_repr (f m)).symm
    -- inv (fwd f) m is defined as sum over i with weight = m.val of repr(fwd f) i • b i
    -- fwd f = ∑ m', f m'
    -- repr is linear, so repr(fwd f) = ∑ m', repr(f m')
    -- But for i with weight = m.val, repr(f m') i = 0 for m' ≠ m by h_repr_support
    apply Subtype.ext
    simp only [inv, fwd]
    have h_expand : (f m : M) = ∑ i, (b.repr (f m)) i • b i := (b.sum_repr (f m)).symm
    rw [h_expand]
    -- Both sides equal ∑ i with weight=i.1=m.val, (b.repr (f m)) i • b i
    have h_lhs_eq : ∀ i ∈ (Finset.univ.filter (fun j => D.corootWeight j.1 j.2 = m.val)),
        (b.repr (∑ m', f m')) i = (b.repr (f m)) i := by
      intro i hi
      have h_repr_linear : b.repr (∑ m', (f m' : M)) = ∑ m', b.repr (f m') := by simp
      rw [h_repr_linear]
      have h_filter : D.corootWeight i.1 i.2 = m.val := by simpa using! hi
      -- (∑ m', b.repr (f m')) i = ∑ m', (b.repr (f m') i)
      have h_sum_apply : (∑ m', b.repr (f m')) i = ∑ m', (b.repr (f m')) i := by simp
      rw [h_sum_apply]
      have h_eq_single : ∑ m' : D.OccurringCorootWeight, (b.repr (f m')) i = (b.repr (f m)) i := by
        apply Finset.sum_eq_single m
        · intro m' _ h_ne
          by_contra h_ne0
          have := h_repr_support m' (f m') i h_ne0
          rw [h_filter] at this
          exact h_ne (Subtype.ext this.symm)
        · simp
      rw [h_eq_single]
    have h_rhs_eq : ∀ i ∉ (Finset.univ.filter (fun j => D.corootWeight j.1 j.2 = m.val)),
        (b.repr (f m)) i = 0 := by
      intro i hi_not_mem
      by_contra h_ne0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_not_mem
      exact hi_not_mem (h_repr_support m (f m) i h_ne0)
    calc ∑ i with D.corootWeight i.1 i.2 = m.val, (b.repr (∑ m', f m')) i • b i
        = ∑ i with D.corootWeight i.1 i.2 = m.val, (b.repr (f m)) i • b i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [h_lhs_eq i hi]
      _ = ∑ i : _, (b.repr (f m)) i • b i := by
          apply Finset.sum_subset (fun i _ => Finset.mem_univ i)
          · intro i _ hi_not_mem
            rw [h_rhs_eq i hi_not_mem]
            simp
  -- Make inv a linear map
  let inv' : M →ₗ[R] ((m : D.OccurringCorootWeight) → D.corootWeightSubmodule m.1) := {
    toFun := fun x m => ⟨∑ i ∈ (Finset.univ.filter (fun i => D.corootWeight i.1 i.2 = m.val)),
        (b.repr x) i • b i, by
      refine Submodule.sum_mem _ fun i hi => ?_
      simp only [Finset.mem_filter] at hi
      rw [corootWeightSubmodule]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi.2, rfl⟩)⟩
    map_add' := fun x y => by
      funext m
      simp [Pi.add_apply, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      funext m
      simp [Pi.smul_apply, Finsupp.smul_apply, Finset.smul_sum, smul_smul]
  }
  -- Prove fwd ∘ inv' = id
  have h_fwd_right : ∀ x : M, fwd (inv' x) = x := by
    intro x
    -- Use b.sum_repr: x = ∑ i, repr x i • b i
    calc fwd (inv' x)
        = ∑ m : D.OccurringCorootWeight, (inv' x m : M) := rfl
      _ = ∑ m : D.OccurringCorootWeight, ∑ i with D.corootWeight i.1 i.2 = m.val, (b.repr x) i • b i := rfl
      _ = x := by
          rw [← b.sum_repr x]
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : (∑ m : D.OccurringCorootWeight, if m.val = D.corootWeight i.1 i.2 then (b.repr (∑ j, (b.repr x) j • b j)) i • b i else 0) =
                 (b.repr (∑ j, (b.repr x) j • b j)) i • b i := by
            let a : D.OccurringCorootWeight := ⟨D.corootWeight i.1 i.2, by simp [Finset.mem_image]⟩
            rw [Finset.sum_eq_single a]
            · simp [a]
            · intro b _ hne
              split
              · exfalso; exact hne (Subtype.ext ‹_›)
              · rfl
            · simp
          rw [← b.sum_repr x]
          convert this using 1 <;> simp [eq_comm]
  have h_inv_left' : ∀ f : (m : D.OccurringCorootWeight) → D.corootWeightSubmodule m.1,
      inv' (fwd f) = f := h_inv_left
  exact LinearEquiv.ofBijective fwd ⟨by
    intro f g hfg
    apply_fun inv' at hfg
    rw [h_inv_left' f, h_inv_left' g] at hfg
    exact hfg
  , by
    intro x
    use inv' x
    exact h_fwd_right x⟩

/-- **Relabelling invariance of the aggregate object in corrected AE.3.**  Any
bijection of supplied basis indices that preserves the actual basis vectors
and their integer weights leaves every aggregate weight submodule unchanged.
This exports no individual multiplicity label as an invariant. -/
theorem corootWeightSubmodule_invariant_under_labelEquiv
    (D₁ D₂ : StandardSl2CorootWeightData (R := R) (M := M))
    (e : (Σ σ, Fin (D₁.strings.dimension σ)) ≃
      (Σ σ, Fin (D₂.strings.dimension σ)))
    (hbasis : ∀ i, D₂.strings.basis (e i) = D₁.strings.basis i)
    (hweight : ∀ i, D₂.corootWeight (e i).1 (e i).2 =
      D₁.corootWeight i.1 i.2)
    (m : ℤ) :
    D₁.corootWeightSubmodule m = D₂.corootWeightSubmodule m := by
  unfold corootWeightSubmodule
  congr 1
  -- Need to show: D₁.strings.basis '' {i | D₁.corootWeight i.1 i.2 = m} = D₂.strings.basis '' {i | D₂.corootWeight i.1 i.2 = m}
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨i, hi, hx⟩
    refine ⟨e i, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq] at hi ⊢
      exact hweight i ▸ hi
    · exact hbasis i ▸ hx
  · rintro ⟨i, hi, hx⟩
    refine ⟨e.symm i, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq] at hi ⊢
      have := hweight (e.symm i)
      rw [Equiv.apply_symm_apply] at this
      exact this ▸ hi
    · rw [← hx]
      exact (hbasis (e.symm i)).symm.trans (by simp)

end StandardSl2CorootWeightData
end VasiuICM

#print axioms VasiuICM.StandardSl2CorootWeightData.corootWeightDecomposition
