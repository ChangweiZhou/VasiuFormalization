import RequestProject.Conditional.StandardHenselianLocalAlgebra

/-!
# Factor selection and functoriality for the henselian factor decomposition
(new-prompt §3, §4)

This file strengthens the standard henselian factor-decomposition package
(`VasiuICM.Conditional.HenselianFiniteAlgebraDecomposition`) with the *canonical
factor data* required to define the selected factor of the completed adjacent
algebra, the action of automorphisms on factor indices, and the identification
of the selected-factor stabilizer with a decomposition group.

The key standard fact is purely product/local-ring algebra:

* `existsUnique_proj_of_map_to_local`: a ring homomorphism from a finite product
  of commutative rings to a local ring factors through **exactly one**
  projection.

Everything else (factor projections, factor idempotents and their orthogonality,
the structure-level `existsUnique_factor_of_map_to_local`) is derived from the
abstract product decomposition `C ≃ₐ[R] (∀ j, Factor j)` carried by the package.

None of this asserts any Vasiu-specific conclusion (no split/full dichotomy,
no transitivity, no factor étaleness).
-/

namespace VasiuICM.Conditional

open scoped BigOperators

/-- **Idempotents in a local ring are trivial.**  In a (commutative) local ring
every idempotent element is `0` or `1`.  This is the connectedness fact behind
factor selection. -/
theorem IsLocalRing.isIdempotentElem_eq_zero_or_one
    {V : Type*} [CommRing V] [IsLocalRing V] {e : V} (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · right
    have h2 : e * e = e * 1 := by rw [he, mul_one]
    exact h.mul_left_cancel h2
  · left
    have h1 : (1 - e) * (1 - e) = (1 - e) * 1 := by
      have : e * e = e := he; ring_nf; ring_nf at this; linear_combination this
    have := h.mul_left_cancel h1
    linear_combination -this

/-
**New-prompt §3 (general form): every unital ring homomorphism from a finite
product of commutative rings to a local ring factors through exactly one
projection.**

This is the standard product/local-ring fact underlying "a map to a local ring
selects a unique local factor".  The images of the standard idempotents
`Pi.single j 1` are orthogonal idempotents of the local ring `V` summing to `1`,
hence all but exactly one vanish; the surviving index is the selected factor and
`g y := f (Pi.single j y)` is the factoring homomorphism.
-/
theorem existsUnique_proj_of_map_to_local
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ j, CommRing (F j)]
    {V : Type*} [CommRing V] [IsLocalRing V] (f : (∀ j, F j) →+* V) :
    ∃! j : ι, ∃ g : F j →+* V, f = g.comp (Pi.evalRingHom F j) := by
  obtain ⟨j, hj⟩ : ∃ j : ι, f (Pi.single j 1) = 1 := by
    have h_sum : ∑ j : ι, f (Pi.single j 1) = 1 := by
      rw [ ← map_sum, eq_comm ];
      rw [ show ( ∑ x : ι, Pi.single x 1 : ( j : ι ) → F j ) = 1 from by ext i; rw [ Finset.sum_apply, Finset.sum_eq_single i ] <;> aesop ] ; simp +decide;
    have h_idempotent : ∀ j : ι, f (Pi.single j 1) = 0 ∨ f (Pi.single j 1) = 1 := by
      intro j
      have h_idempotent : IsIdempotentElem (f (Pi.single j 1)) := by
        simp +decide [ IsIdempotentElem ];
        rw [ ← map_mul, ← Pi.single_mul ] ; aesop;
      -- Lean v4.37: `grind +suggestions` needs a suggestions engine; argue directly instead.
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (f (Pi.single j 1)) with hu | hu
      · right
        exact hu.mul_left_cancel (by rw [h_idempotent.eq, mul_one])
      · left
        exact hu.mul_left_cancel (by rw [mul_zero, sub_mul, one_mul, h_idempotent.eq, sub_self])
    contrapose! h_sum; aesop;
  refine' ⟨ j, _, _ ⟩;
  · refine' ⟨ _, _ ⟩;
    refine' { .. };
    use fun x => f ( Pi.single j x );
    lia;
    all_goals norm_num [ funext_iff, RingHom.ext_iff ];
    all_goals norm_num [ ← map_mul, ← map_add ] at *;
    · intro x y; congr; ext i; by_cases hi : i = j <;> aesop;
    · intro x y; congr; ext i; by_cases hi : i = j <;> aesop;
    · intro x; rw [ ← sub_eq_zero ] ; simp +decide [ ← map_sub ] ;
      have h_zero : f (Pi.single j (x j) - x) = 0 := by
        have h_zero : (Pi.single j (x j) - x) * Pi.single j 1 = 0 := by
          ext i; by_cases hi : i = j <;> simp +decide [ hi ] ;
          aesop
        simpa [ hj ] using! congr_arg f h_zero;
      rw [ ← neg_sub, map_neg, h_zero, neg_zero ];
  · rintro k ⟨ g, hg ⟩;
    by_cases hk : k = j <;> simp_all +decide

/-! ## Structure-level canonical factor data (new-prompt §3) -/

namespace HenselianFiniteAlgebraDecomposition

variable {R C : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing C] [Algebra R C] (P : HenselianFiniteAlgebraDecomposition R C)

/-- **New-prompt §3: the factor projection `C →ₐ[R] Factor j`.**  It is the
composite of the abstract product decomposition with the `j`-th coordinate
evaluation. -/
noncomputable def factorProjection (j : P.Index) :
    letI := P.factor_commRing j; letI := P.factor_algebra j
    C →ₐ[R] P.Factor j :=
  letI := fun i => P.factor_commRing i
  letI := fun i => P.factor_algebra i
  (Pi.evalAlgHom R P.Factor j).comp P.decomposition.toAlgHom

/-- **New-prompt §3: the factor idempotent `factorIdempotent j ∈ C`.**  It is the
preimage under the decomposition of the standard idempotent `Pi.single j 1`. -/
noncomputable def factorIdempotent (j : P.Index) : C :=
  letI := fun i => P.factor_commRing i
  letI := fun i => P.factor_algebra i
  letI := P.indexDecEq
  P.decomposition.symm (Pi.single j 1)

/-
**New-prompt §3: each factor idempotent is idempotent.**
-/
theorem factorIdempotent_isIdempotent (j : P.Index) :
    IsIdempotentElem (P.factorIdempotent j) := by
  simp +decide [ IsIdempotentElem ];
  convert P.decomposition.injective.eq_iff.mp _;
  unfold factorIdempotent;
  cases P;
  ext i; by_cases hi : i = j <;> simp +decide [ hi ] ;
  rw [ hi, Pi.single_eq_same, one_mul ]

/-
**New-prompt §3: distinct factor idempotents are orthogonal.**
-/
theorem factorIdempotent_orthogonal {j k : P.Index} (h : j ≠ k) :
    P.factorIdempotent j * P.factorIdempotent k = 0 := by
  -- (Mathlib v4.31.0) direct proof; the generated `convert` script no longer closed the goals.
  letI := fun i => P.factor_commRing i
  letI := fun i => P.factor_algebra i
  letI := P.indexDecEq
  apply P.decomposition.injective
  rw [map_mul, map_zero]
  unfold factorIdempotent
  simp only [AlgEquiv.apply_symm_apply]
  ext i
  by_cases hij : i = j
  · subst hij
    simp [Pi.single_apply, h]
  · simp [Pi.single_apply, hij]

/-
**New-prompt §3: the factor idempotents sum to `1`.**
-/
theorem sum_factorIdempotent_eq_one :
    letI := P.indexFintype
    ∑ j, P.factorIdempotent j = 1 := by
  obtain ⟨I, hI⟩ := P;
  rename_i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈;
  convert h₈.injective.eq_iff.mp _;
  unfold VasiuICM.Conditional.HenselianFiniteAlgebraDecomposition.factorIdempotent; aesop;

/-- **New-prompt §3: factor projections detect precisely their own
primitive idempotent.** -/
@[simp]
theorem factorProjection_factorIdempotent (j k : P.Index) :
    letI := fun i => P.factor_commRing i
    letI := fun i => P.factor_algebra i
    letI := P.indexDecEq
    P.factorProjection j (P.factorIdempotent k) = Pi.single k 1 j := by
  letI := fun i => P.factor_commRing i
  letI := fun i => P.factor_algebra i
  letI := P.indexDecEq
  simp [HenselianFiniteAlgebraDecomposition.factorProjection,
    HenselianFiniteAlgebraDecomposition.factorIdempotent]

/-
**New-prompt §3: the `j`-th projection sends its own idempotent to `1`.**
-/
theorem factorProjection_factorIdempotent_self (j : P.Index) :
    letI := P.factor_commRing j; letI := P.factor_algebra j
    P.factorProjection j (P.factorIdempotent j) = 1 := by
  unfold HenselianFiniteAlgebraDecomposition.factorProjection HenselianFiniteAlgebraDecomposition.factorIdempotent;
  simp +decide [ AlgEquiv.apply_symm_apply ]

/-
**New-prompt §3 (structure form): a unital ring homomorphism from `C` to a
local ring factors through exactly one local factor.**  This is the transport of
`existsUnique_proj_of_map_to_local` along the product decomposition; it is the
fact that lets the section select a unique local factor.
-/
theorem existsUnique_factor_of_map_to_local {V : Type*} [CommRing V] [IsLocalRing V]
    (f : C →+* V) :
    ∃! j : P.Index, ∃ g : (letI := P.factor_commRing j; (P.Factor j →+* V)),
      letI := P.factor_commRing j; letI := P.factor_algebra j
      f = g.comp (P.factorProjection j).toRingHom := by
  convert existsUnique_proj_of_map_to_local ( f.comp P.decomposition.symm.toRingHom ) using 1;
  · ext j; constructor <;> rintro ⟨ g, hg ⟩;
    · use g;
      ext; simp [hg];
      congr! 1;
      first
        | rfl
        | convert P.decomposition.apply_symm_apply _ |> congr_arg ( fun x => x j ) using 1
      all_goals first | rfl | simp [factorProjection]
    · refine' ⟨ g, _ ⟩;
      convert congr_arg ( fun f => f.comp P.decomposition.toRingHom ) hg using 1;
      obtain ⟨ n, hn ⟩ := P;
      ext; simp +decide ;
      first
        | exact congr_arg f ( Eq.symm ( AlgEquiv.symm_apply_apply _ _ ) )
        | rfl
        | simp
  · exact P.indexFintype;
  · exact P.indexDecEq

end HenselianFiniteAlgebraDecomposition

/-! ## Automorphism functoriality of the henselian factor decomposition
(new-prompt §4)

An `R`-algebra automorphism of `C` permutes the local factors and induces an
`R`-algebra isomorphism between a factor and its image factor.  Because the
product decomposition carried by `HenselianFiniteAlgebraDecomposition` is a
*chosen* (non-canonical) equivalence, deriving the permutation and the factor
equivalences purely from that chosen decomposition is artificial; per the
external-package discipline (new-prompt §4, §28, "functoriality of henselian
factors under automorphisms" is a permitted standard package) the functoriality
data is recorded here as an explicit interface.

It records **only** the standard functoriality:

* a group homomorphism `C ≃ₐ[R] C → Equiv.Perm Index` (`factorPermutation`),
* factorwise `R`-algebra isomorphisms `Factor j ≃ₐ[R] Factor (perm σ j)`, and
* compatibility with the factor projections.

It does **not** assert transitivity, any stabilizer order, the split/full
dichotomy, or étaleness — those are Vasiu-specific and proved from the actual
invariant action downstream. -/

/-- **New-prompt §4: functoriality of the henselian factor decomposition under
`R`-algebra automorphisms.**  Standard external package (new-prompt §28). -/
structure HenselianFactorFunctoriality
    {R C : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
    [CommRing C] [Algebra R C] (P : HenselianFiniteAlgebraDecomposition R C) where
  /-- The permutation of factor indices induced by an `R`-algebra automorphism. -/
  factorPermutation : (C ≃ₐ[R] C) →* Equiv.Perm P.Index
  /-- The `R`-algebra isomorphism from a factor to its image factor. -/
  factorEquiv : (σ : C ≃ₐ[R] C) → (j : P.Index) →
      letI := P.factor_commRing j; letI := P.factor_algebra j
      letI := P.factor_commRing (factorPermutation σ j)
      letI := P.factor_algebra (factorPermutation σ j)
      (P.Factor j ≃ₐ[R] P.Factor (factorPermutation σ j))
  /-- Compatibility with the factor projections: applying `σ` and projecting to
  the image factor equals projecting to the source factor and transporting. -/
  factorEquiv_comp_projection : ∀ (σ : C ≃ₐ[R] C) (j : P.Index),
      letI := fun i => P.factor_commRing i
      letI := fun i => P.factor_algebra i
      (P.factorProjection (factorPermutation σ j)).comp σ.toAlgHom
        = (factorEquiv σ j).toAlgHom.comp (P.factorProjection j)
  /-- Functoriality on the canonical primitive factor idempotents.  This is part
  of the standard factor-functoriality data, not a transitivity assumption. -/
  map_factorIdempotent : ∀ (σ : C ≃ₐ[R] C) (j : P.Index),
      σ (P.factorIdempotent j) = P.factorIdempotent (factorPermutation σ j)

namespace HenselianFactorFunctoriality

variable {R C : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing C] [Algebra R C] {P : HenselianFiniteAlgebraDecomposition R C}
  (F : HenselianFactorFunctoriality P)

/-- **New-prompt §4: the induced action of a group `Q` on factor indices.**  For a
group action `Q →* (C ≃ₐ[R] C)` the factor-index permutation homomorphism
composes to a `MulAction Q P.Index`.  This is a plain consequence of
functoriality (`factorPermutation` being a monoid homomorphism); it carries no
transitivity claim. -/
noncomputable def factorIndexAction {Q : Type*} [Group Q] (ρ : Q →* (C ≃ₐ[R] C)) :
    MulAction Q P.Index :=
  MulAction.compHom _ (F.factorPermutation.comp ρ)

end HenselianFactorFunctoriality

end VasiuICM.Conditional