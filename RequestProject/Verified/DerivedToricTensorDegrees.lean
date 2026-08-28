import RequestProject.Verified.MixedTensorConventions
import RequestProject.Tensors

/-!
# Degrees of the derived and toric tensor families

This file continues the concrete formalization of Sections 3.2–3.3 of
`Vasiu_integral_models_streamlined.tex`.  It packages the projector, Killing
form, and inverse Killing form as three degree-four mixed tensors, packages the
toric idempotents as degree-two mixed tensors, and computes the degree of their
union.
-/

universe uK uM uI

namespace VasiuICM

variable {K : Type uK} {M : Type uM}
variable [CommRing K] [AddCommGroup M] [Module K M]

/-- **The three derived-group tensors — §3.2, before Proposition
`prop:lie-recovery`.**

The source regards the projector `π₀`, the Killing-form map `B`, and its inverse
`B*` as elements of `(W ⊗ W*)^{⊗2}`, hence as three mixed tensors of bidegree
`(2,2)`.  This constructor packages any supplied realizations of those three
tensors with exactly that source bidegree. -/
def derivedTensorFamily
    (projector killing inverseKilling : MixedTensorComponent K M 2 2) :
    MixedTensorFamily K M (Fin 3) where
  contravariantDegree := fun _ => 2
  covariantDegree := fun _ => 2
  tensor
    | ⟨0, _⟩ => projector
    | ⟨1, _⟩ => killing
    | ⟨2, _⟩ => inverseKilling

/-- **Projector member of the derived family — §3.2.**
The zeroth member of `derivedTensorFamily` is the source's projector `π₀`. -/
@[simp] theorem derivedTensorFamily_projector
    (projector killing inverseKilling : MixedTensorComponent K M 2 2) :
    (derivedTensorFamily projector killing inverseKilling).tensor 0 = projector := by
  rfl

/-- **Killing-form member of the derived family — §3.2.**
The first member of `derivedTensorFamily` is the source's map `B`. -/
@[simp] theorem derivedTensorFamily_killing
    (projector killing inverseKilling : MixedTensorComponent K M 2 2) :
    (derivedTensorFamily projector killing inverseKilling).tensor 1 = killing := by
  rfl

/-- **Inverse-Killing member of the derived family — §3.2.**
The second member of `derivedTensorFamily` is the source's map `B*`. -/
@[simp] theorem derivedTensorFamily_inverseKilling
    (projector killing inverseKilling : MixedTensorComponent K M 2 2) :
    (derivedTensorFamily projector killing inverseKilling).tensor 2 = inverseKilling := by
  rfl

/-- **Degree-four assertion for each derived tensor — §3.2.**
The source identifies all of `π₀`, `B`, and `B*` with tensors of degree four. -/
@[simp] theorem derivedTensorFamily_memberDegree
    (projector killing inverseKilling : MixedTensorComponent K M 2 2)
    (i : Fin 3) :
    (derivedTensorFamily projector killing inverseKilling).memberDegree i = 4 := by
  simp [MixedTensorFamily.memberDegree, derivedTensorFamily]

/-- **Degree of the three-tensor derived family — §3.2.**
The maximal degree of the source family `(π₀,B,B*)` is exactly four. -/
@[simp] theorem derivedTensorFamily_degree
    (projector killing inverseKilling : MixedTensorComponent K M 2 2) :
    (derivedTensorFamily projector killing inverseKilling).degree = 4 := by
  apply le_antisymm
  · rw [MixedTensorFamily.degree_le_iff]
    intro (i : Fin 3)
    exact (derivedTensorFamily_memberDegree projector killing inverseKilling i).le
  · exact (derivedTensorFamily_memberDegree projector killing inverseKilling ⟨0, by decide⟩).symm.le.trans (MixedTensorFamily.memberDegree_le_degree _ _)

/-- **Toric idempotent tensor family — Lemma (Toric tensors), §3.3.**

The source's weight-space projectors are endomorphisms and therefore mixed
tensors of bidegree `(1,1)`, i.e. degree two.  This constructor packages an
arbitrary finite family of those supplied idempotent tensors. -/
def toricTensorFamily {ι : Type uI} [Fintype ι]
    (idempotents : ι → MixedTensorComponent K M 1 1) :
    MixedTensorFamily K M ι where
  contravariantDegree := fun _ => 1
  covariantDegree := fun _ => 1
  tensor := idempotents

/-- **Degree-two assertion for each toric tensor — Lemma (Toric tensors),
§3.3.**  Every weight-space projector in the source's toric family has degree
two. -/
@[simp] theorem toricTensorFamily_memberDegree {ι : Type uI} [Fintype ι]
    (idempotents : ι → MixedTensorComponent K M 1 1) (i : ι) :
    (toricTensorFamily idempotents).memberDegree i = 2 := by
  rfl

/-- **Degree bound for the toric family — Lemma (Toric tensors), §3.3.**
The maximal degree is at most two (and is zero when the finite family is
empty). -/
theorem toricTensorFamily_degree_le {ι : Type uI} [Fintype ι]
    (idempotents : ι → MixedTensorComponent K M 1 1) :
    (toricTensorFamily idempotents).degree ≤ 2 := by
  rw [MixedTensorFamily.degree_le_iff]
  intro i
  rfl

/-- **Degree of the combined Hodge tensor family — Corollary (Admissible
tensors for Hodge data), §3.3.**

The union of the three degree-four derived tensors with any finite family of
degree-two toric projectors has maximal degree exactly four.  This is a
low-degree admissible candidate; it is not asserted to be the complete
locus-defining family. -/
@[simp] theorem derived_sum_toric_degree {ι : Type uI} [Fintype ι]
    (projector killing inverseKilling : MixedTensorComponent K M 2 2)
    (idempotents : ι → MixedTensorComponent K M 1 1) :
    ((derivedTensorFamily projector killing inverseKilling).sum
      (toricTensorFamily idempotents)).degree = 4 := by
  rw [MixedTensorFamily.degree_sum]
  rw [derivedTensorFamily_degree]
  exact max_eq_left_of_lt (Nat.lt_of_le_of_lt (toricTensorFamily_degree_le idempotents) (by norm_num))

/-- **Concrete degree form of the Corollary (Admissible tensors for Hodge
 data), §3.3.**

Given the source's geometric reductivity and self-duality conclusions, the
actual combined mixed-tensor family is admissible at every `p ≥ 5`.  This
attaches the degree bound only to that admissible family and does not claim it
alone defines the full Hodge locus.  Unlike the older abstract assembly
`admissible_for_hodge`, its degree argument is tied to the explicit
derived/toric family constructed above. -/
theorem explicit_family_admissible_for_hodge {ι : Type uI} [Fintype ι]
    {p : ℕ} (hp : 5 ≤ p)
    (projector killing inverseKilling : MixedTensorComponent K M 2 2)
    (idempotents : ι → MixedTensorComponent K M 1 1)
    {IntegrallyReductiveG SelfDualLattice : Prop}
    (hreductive : IntegrallyReductiveG) (hselfDual : SelfDualLattice) :
    AdmissibleAtP p IntegrallyReductiveG SelfDualLattice
      (((derivedTensorFamily projector killing inverseKilling).sum
        (toricTensorFamily idempotents)).degree) := by
  simp [derived_sum_toric_degree]
  exact ⟨hreductive, hselfDual, degree_four_le_bound hp⟩

end VasiuICM
