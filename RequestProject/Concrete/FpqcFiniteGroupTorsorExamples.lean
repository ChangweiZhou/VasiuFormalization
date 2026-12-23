import RequestProject.Concrete.GlobalFpqcTorsorQuotient

/-!
# Negative tests for the actual fpqc torsor condition

The tests of `RequestProject/Concrete/FiniteGroupQuotientExamples.lean` (nonfree actions, whose
canonical torsor map is actually not bijective) are retained unchanged.  This file adds the two
guards demanded by the strengthened, source-correct torsor notion.

**1. The actual canonical-map condition must not be silently treated as faithful flatness.**
For the actual trivial group acting on `ZMod 2` over `ℤ`, the actual canonical map
`ZMod 2 ⊗_ℤ ZMod 2 → ∏_Γ ZMod 2` is actually **bijective**
(`isFiniteGroupTorsor_zmod_two`), while `ZMod 2` is actually **not** faithfully flat over `ℤ`
(`not_faithfullyFlat_int_zmod_two`) — the actual structure map is actually not even injective.
Hence `IsFpqcFiniteGroupTorsor ℤ (ZMod 2) Γ` actually fails
(`not_isFpqcFiniteGroupTorsor_zmod_two`): the actual implication

  `IsFiniteGroupTorsor R A Γ → Module.FaithfullyFlat R A`

is actually **false** (`not_faithfullyFlat_of_isFiniteGroupTorsor`), so the actual fpqc datum of
`IsFpqcFiniteGroupTorsor` really is extra content, and no étaleness conclusion may be drawn from
the canonical-map condition alone.  The same happens for the actual zero ring
(`isFiniteGroupTorsor_zeroRing`, `not_isFpqcFiniteGroupTorsor_zeroRing`), where `Spec A = ∅` is
visibly not an actual cover.

**2. The actual fpqc hypothesis is genuinely used for general-target descent.**
`fpqc_hypothesis_load_bearing` records that dropping surjectivity from the actual fpqc datum
actually destroys the actual general-target descent theorem used to prove the actual quotient
universal property: along the actual flat, non-surjective cover `Spec 0 ⟶ Spec ℤ` two distinct
morphisms into `Spec ℤ[X]` become equal.
-/

universe u v

namespace VasiuICM.FiniteGroupQuotient.Examples

open TensorProduct AlgebraicGeometry CategoryTheory
open VasiuICM.FiniteGroupQuotient

/-! ## 1. The actual trivial group, and its actual trivial action -/

section TrivialGroupAction

/-- The actual (necessarily trivial) action of the actual trivial group `PUnit` on `A`. -/
instance punitMulSemiringAction (A : Type u) [CommRing A] : MulSemiringAction PUnit.{v + 1} A :=
  MulSemiringAction.compHom A (1 : PUnit.{v + 1} →* RingAut A)

@[simp]
theorem punit_smul {A : Type u} [CommRing A] (γ : PUnit.{v + 1}) (a : A) : γ • a = a := rfl

instance punitSMulCommClass (A : Type u) [CommRing A] (R : Type*) [CommRing R] [Algebra R A] :
    SMulCommClass PUnit.{v + 1} R A where
  smul_comm _ _ _ := rfl

end TrivialGroupAction

/-! ## 2. The actual canonical map for the actual trivial group -/

section PUnitTorsor

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- For the actual trivial group the actual canonical torsor map is actually the actual
multiplication map `A ⊗_R A → A` in every component. -/
theorem torsorMap_punit_apply (x : A ⊗[R] A) (γ : PUnit.{v + 1}) :
    torsorMap R A PUnit.{v + 1} x γ = Algebra.TensorProduct.lmul' R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- If the actual multiplication map `A ⊗_R A → A` is actually split by `a ↦ a ⊗ 1`, then the
actual canonical torsor map of the actual trivial group is actually bijective. -/
theorem isFiniteGroupTorsor_punit_of_splitting
    (hsplit : ∀ x : A ⊗[R] A, (Algebra.TensorProduct.lmul' R x) ⊗ₜ[R] (1 : A) = x) :
    IsFiniteGroupTorsor R A PUnit.{v + 1} := by
  constructor
  · intro x y hxy
    have h : torsorMap R A PUnit.{v + 1} x PUnit.unit =
        torsorMap R A PUnit.{v + 1} y PUnit.unit := congrFun hxy PUnit.unit
    rw [torsorMap_punit_apply, torsorMap_punit_apply] at h
    rw [← hsplit x, ← hsplit y, h]
  · intro f
    refine ⟨f PUnit.unit ⊗ₜ[R] (1 : A), ?_⟩
    funext γ
    cases γ
    simp

/-- If the actual structure map `R → A` is actually surjective then the actual multiplication
map `A ⊗_R A → A` is actually split by `a ↦ a ⊗ 1`: every actual pure tensor `a ⊗ b` is actually
`(a·b) ⊗ 1`. -/
theorem tmul_one_lmul'_of_surjective (hsur : Function.Surjective (algebraMap R A))
    (x : A ⊗[R] A) : (Algebra.TensorProduct.lmul' R x) ⊗ₜ[R] (1 : A) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      obtain ⟨r, rfl⟩ := hsur b
      have hra : (r • a : A) = a * algebraMap R A r := by rw [Algebra.smul_def, mul_comm]
      have : a ⊗ₜ[R] (algebraMap R A r) = (a * algebraMap R A r) ⊗ₜ[R] (1 : A) :=
        calc a ⊗ₜ[R] (algebraMap R A r)
            = a ⊗ₜ[R] (r • (1 : A)) := by rw [Algebra.algebraMap_eq_smul_one]
          _ = (r • a) ⊗ₜ[R] (1 : A) := by
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          _ = (a * algebraMap R A r) ⊗ₜ[R] (1 : A) := by rw [hra]
      simpa using! this.symm
  | add x y hx hy => rw [map_add, TensorProduct.add_tmul, hx, hy]

/-- **The actual trivial group actually gives an actual fpqc torsor when the actual structure
map is actually bijective.**  This is the actual nonvacuity witness for the actual strengthened
condition: `IsFpqcFiniteGroupTorsor` is actually inhabited. -/
theorem isFpqcFiniteGroupTorsor_of_bijective_algebraMap
    (hbij : Function.Bijective (algebraMap R A)) :
    IsFpqcFiniteGroupTorsor R A PUnit.{v + 1} := by
  refine ⟨isFiniteGroupTorsor_punit_of_splitting (tmul_one_lmul'_of_surjective hbij.2), ?_⟩
  exact Module.FaithfullyFlat.of_linearEquiv R R
    (LinearEquiv.ofBijective (Algebra.linearMap R A) hbij).symm

end PUnitTorsor

/-! ## 2′. `ZMod 2` over `ℤ`: the actual canonical map is bijective, faithful flatness fails -/

section ZModTwo

/-- The actual canonical map is `a ⊗ b ↦ (γ ↦ a·b)` for the actual trivial action. -/
theorem torsorMap_zmod_two_apply (x : ZMod 2 ⊗[ℤ] ZMod 2) (γ : PUnit.{1}) :
    torsorMap ℤ (ZMod 2) PUnit.{1} x γ = Algebra.TensorProduct.lmul' ℤ x :=
  torsorMap_punit_apply x γ

/-- Every actual element of `ZMod 2 ⊗_ℤ ZMod 2` is actually of the form `a ⊗ 1`; concretely,
the actual multiplication map is actually split by `a ↦ a ⊗ 1`. -/
theorem tmul_one_lmul' (x : ZMod 2 ⊗[ℤ] ZMod 2) :
    (Algebra.TensorProduct.lmul' ℤ x) ⊗ₜ[ℤ] (1 : ZMod 2) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      have hb : b = 0 ∨ b = 1 := by revert b; decide
      rcases hb with rfl | rfl <;> simp
  | add x y hx hy =>
      rw [map_add, TensorProduct.add_tmul, hx, hy]

/-- **The actual canonical torsor map is actually bijective for `ℤ → ZMod 2`** and the actual
trivial group: `ZMod 2 ⊗_ℤ ZMod 2 → ZMod 2` is actually an isomorphism because `ZMod 2` is an
actual quotient of `ℤ`.  So the actual Hopf–Galois/canonical-map condition actually holds. -/
theorem isFiniteGroupTorsor_zmod_two : IsFiniteGroupTorsor ℤ (ZMod 2) PUnit.{1} :=
  isFiniteGroupTorsor_punit_of_splitting tmul_one_lmul'

/-- **`ZMod 2` is actually not faithfully flat over `ℤ`**: an actual faithfully flat algebra has
an actual injective structure map, and `ℤ → ZMod 2` actually kills `2`. -/
theorem not_faithfullyFlat_int_zmod_two : ¬ Module.FaithfullyFlat ℤ (ZMod 2) := by
  intro h
  have hinj : Function.Injective (algebraMap ℤ (ZMod 2)) :=
    (RingHom.faithfullyFlat_algebraMap_iff.mpr h).injective
  have h2 : algebraMap ℤ (ZMod 2) 2 = algebraMap ℤ (ZMod 2) 0 := by decide
  exact (by decide : (2 : ℤ) ≠ 0) (hinj h2)

/-- **The actual fpqc torsor condition actually fails** for `ℤ → ZMod 2` with the actual trivial
group, although the actual canonical-map condition holds. -/
theorem not_isFpqcFiniteGroupTorsor_zmod_two :
    ¬ IsFpqcFiniteGroupTorsor ℤ (ZMod 2) PUnit.{1} := fun h =>
  not_faithfullyFlat_int_zmod_two h.faithfullyFlat

/-- **The actual guard**: the actual canonical-map (Hopf–Galois) condition must never be
silently treated as actual faithful flatness — the actual implication is actually false. -/
theorem not_faithfullyFlat_of_isFiniteGroupTorsor :
    ¬ ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (Γ : Type) [Group Γ]
        [MulSemiringAction Γ A] [SMulCommClass Γ R A],
        IsFiniteGroupTorsor R A Γ → Module.FaithfullyFlat R A := by
  intro h
  exact not_faithfullyFlat_int_zmod_two
    (h ℤ (ZMod 2) PUnit.{1} isFiniteGroupTorsor_zmod_two)

end ZModTwo

/-! ## 3. The actual zero ring: an actual empty "cover" -/

section ZeroRing

/-- For the actual zero ring the actual canonical map is actually bijective for trivial
reasons — both sides are actually trivial. -/
theorem isFiniteGroupTorsor_zeroRing : IsFiniteGroupTorsor ℤ PUnit.{1} PUnit.{1} := by
  constructor
  · intro x y _
    exact Subsingleton.elim x y
  · intro f
    exact ⟨0, Subsingleton.elim _ _⟩

/-- The actual zero ring is actually not faithfully flat over `ℤ`: `Spec 0 = ∅` is actually not
an actual cover of `Spec ℤ`. -/
theorem not_faithfullyFlat_int_zeroRing : ¬ Module.FaithfullyFlat ℤ PUnit.{1} := by
  intro h
  have hinj : Function.Injective (algebraMap ℤ PUnit.{1}) :=
    (RingHom.faithfullyFlat_algebraMap_iff.mpr h).injective
  exact (by decide : (1 : ℤ) ≠ 0) (hinj (Subsingleton.elim _ _))

/-- The actual fpqc torsor condition actually fails for the actual zero ring. -/
theorem not_isFpqcFiniteGroupTorsor_zeroRing :
    ¬ IsFpqcFiniteGroupTorsor ℤ PUnit.{1} PUnit.{1} := fun h =>
  not_faithfullyFlat_int_zeroRing h.faithfullyFlat

end ZeroRing

/-! ## 3′. Nonvacuity: an actual fpqc torsor, and its actual full quotient universal property -/

section Nonvacuity

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]

/-- The actual structure map of the actual invariant algebra of the actual trivial group is
actually bijective: every actual element is actually invariant. -/
theorem bijective_algebraMap_punitInvariants :
    Function.Bijective
      (algebraMap (invariantSubalgebra O A PUnit.{u + 1}) A) :=
  ⟨algebraMap_invariantSubalgebra_injective O A PUnit.{u + 1},
    fun a => ⟨⟨a, fun _ => rfl⟩, rfl⟩⟩

/-- **An actual instance of the actual strengthened torsor condition.**  The actual trivial
group acting on any actual algebra actually satisfies `IsFpqcFreeQuotientAction`, so the actual
hypotheses of the actual theorems of `FpqcFiniteGroupTorsor.lean` are actually satisfiable and
those theorems are actually not vacuous. -/
theorem isFpqcFreeQuotientAction_punit : IsFpqcFreeQuotientAction O A PUnit.{u + 1} :=
  isFpqcFiniteGroupTorsor_of_bijective_algebraMap (bijective_algebraMap_punitInvariants O A)

/-- **An actual witness of the actual full Scheme-4 universal property produced by the actual
fpqc route**, with no imported statement: the actual quotient of `Spec A` by the actual trivial
group is actually `Spec A^Γ`, tested against **all** scheme targets. -/
theorem isFiniteLevelQuotient_punit :
    VasiuICM.FiniteLevel.IsFiniteLevelQuotient (specAction O A PUnit.{u + 1}) ⊤
      (quotientProj O A PUnit.{u + 1}) :=
  isFiniteLevelQuotient_quotientProj_of_fpqc (isFpqcFreeQuotientAction_punit O A)

/-- The same actual witness for the actual global torsor datum. -/
theorem isGlobalFpqcTorsor_punit :
    IsGlobalFpqcTorsor (specAction O A PUnit.{u + 1}) ⊤ (quotientProj O A PUnit.{u + 1}) :=
  isGlobalFpqcTorsor_quotientProj O A PUnit.{u + 1} (isFpqcFreeQuotientAction_punit O A)

end Nonvacuity

/-! ## 4. The actual fpqc hypothesis is genuinely used in the actual descent step -/

/-- **The actual fpqc hypothesis is load-bearing for the actual general-target descent
theorem** used in `isFiniteLevelQuotient_quotientProj_of_fpqc`: along the actual flat but
non-surjective cover `Spec 0 ⟶ Spec ℤ`, morphisms into `Spec ℤ[X]` actually do **not** descend
(the two actual evaluation morphisms become equal), so uniqueness of the actual descended
morphism fails.  Consequently the actual faithful flatness half of `IsFpqcFiniteGroupTorsor`
cannot be dropped from the actual quotient universal property. -/
theorem fpqc_hypothesis_load_bearing :
    ¬ VasiuICM.FpqcDescent.DescendsMorphismsAlong VasiuICM.FpqcDescent.trivialCover
      (Spec (CommRingCat.of (Polynomial ℤ))) :=
  VasiuICM.FpqcDescent.not_descendsMorphismsAlong_trivialCover

end VasiuICM.FiniteGroupQuotient.Examples
