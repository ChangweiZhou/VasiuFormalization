import RequestProject.Verified.FamilyFlatJointInjectivity

/-!
# The `n`-chart coordinate equalizer of a quotient-indexed diagram

This file develops, for an arbitrary finite family of charts, the algebra of
chartwise coordinate families agreeing on all pairwise overlaps:

```
E = { x : ∀ i, B i | ∀ i j, restrictLeft i j (x i) = restrictRight i j (x j) } .
```

The two-chart slice of this construction is
`AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.coordinateEqualizer`;
everything below is the `n`-chart generalisation of the basic theory attached
to it:

* `evaluate` — the canonical chart evaluations, and `ext_of_forall_evaluate`;
* `algebraMap_injective` — the global scalars embed, for an exhaustive closed
  cover `⨅ i, I i = ⊥` whose chart algebras detect their own chart ideal;
* `chartBaseChangeEquiv` — Milnor patching in its useful form: if the chart
  evaluation is surjective with kernel exactly `I i • E`, then
  `(R ⧸ I i) ⊗[R] E ≃ B i`;
* the ambient section: for a global ambient algebra `A` surjecting onto every
  chart compatibly with the overlaps, `ambientMap : A →ₐ[R] E`, its kernel
  `⨅ i, ker (p i)`, the `n`-chart Milnor lifting criterion
  `ambientMap_surjective_of_kernel_lifting` for its surjectivity, and the
  chart kernel computation `ker_evaluate_eq_smul`.

No flatness or distributivity is used here; those enter when the hypotheses of
the ambient section are discharged.
-/

open TensorProduct

namespace VasiuICM

namespace FamilyChartEqualizer

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v}
variable (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable (Q : ι → ι → Type w) [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
variable (rl : ∀ i j, B i →ₐ[R] Q i j) (rr : ∀ i j, B j →ₐ[R] Q i j)

/-- The algebra of chartwise coordinate families which agree on every pairwise
overlap. -/
def Equalizer : Subalgebra R (∀ i, B i) where
  carrier := {x | ∀ i j, rl i j (x i) = rr i j (x j)}
  mul_mem' := by
    intro x y hx hy i j
    simpa only [Pi.mul_apply, map_mul] using! congrArg₂ (· * ·) (hx i j) (hy i j)
  add_mem' := by
    intro x y hx hy i j
    simpa only [Pi.add_apply, map_add] using! congrArg₂ (· + ·) (hx i j) (hy i j)
  algebraMap_mem' r := by
    intro i j
    simp only [Pi.algebraMap_apply, AlgHom.commutes]

variable {B Q rl rr}

theorem mem_equalizer_iff (x : ∀ i, B i) :
    x ∈ Equalizer B Q rl rr ↔ ∀ i j, rl i j (x i) = rr i j (x j) :=
  Iff.rfl

theorem compatible (x : Equalizer B Q rl rr) (i j : ι) :
    rl i j (x.1 i) = rr i j (x.1 j) :=
  x.2 i j

variable (B Q rl rr)

/-- The canonical evaluation of the equalizer at one chart. -/
def evaluate (i : ι) : Equalizer B Q rl rr →ₐ[R] B i :=
  (Pi.evalAlgHom R B i).comp (Equalizer B Q rl rr).val

@[simp]
theorem evaluate_apply (i : ι) (x : Equalizer B Q rl rr) : evaluate B Q rl rr i x = x.1 i :=
  rfl

/-- The chart evaluations are jointly injective — by construction. -/
theorem ext_of_forall_evaluate {x y : Equalizer B Q rl rr}
    (h : ∀ i, evaluate B Q rl rr i x = evaluate B Q rl rr i y) : x = y :=
  Subtype.ext (funext h)

/-- The global scalars embed into the equalizer, provided the cover is
exhaustive and each chart algebra detects exactly its own chart ideal. -/
theorem algebraMap_injective [Fintype ι] (I : ι → Ideal R) (hbot : (⨅ i, I i) = ⊥)
    (hker : ∀ i, ∀ r : R, algebraMap R (B i) r = 0 → r ∈ I i) :
    Function.Injective (algebraMap R (Equalizer B Q rl rr)) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have hzero : ∀ i, algebraMap R (B i) r = 0 := by
    intro i
    have : (algebraMap R (Equalizer B Q rl rr) r).1 i = 0 := by rw [hr]; rfl
    exact this
  have hmem : r ∈ ⨅ i, I i := Submodule.mem_iInf _ |>.2 fun i => hker i r (hzero i)
  rw [hbot] at hmem
  exact hmem

/-! ## Chart base change -/

section ChartBaseChange

variable {B Q rl rr}

/-- Milnor patching in its useful form: if a chart evaluation is surjective
with kernel exactly `I i • E`, then the chart algebra *is* the chart base
change of the equalizer. -/
noncomputable def chartBaseChangeEquiv (I : Ideal R) (i : ι)
    (hsurj : Function.Surjective (evaluate B Q rl rr i))
    (hker : LinearMap.ker (evaluate B Q rl rr i).toLinearMap =
      I • (⊤ : Submodule R (Equalizer B Q rl rr))) :
    (R ⧸ I) ⊗[R] (Equalizer B Q rl rr) ≃ₗ[R] B i :=
  (TensorProduct.quotTensorEquivQuotSMul (Equalizer B Q rl rr) I).trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((evaluate B Q rl rr i).toLinearMap.quotKerEquivOfSurjective hsurj))

@[simp]
theorem chartBaseChangeEquiv_one_tmul (I : Ideal R) (i : ι)
    (hsurj : Function.Surjective (evaluate B Q rl rr i))
    (hker : LinearMap.ker (evaluate B Q rl rr i).toLinearMap =
      I • (⊤ : Submodule R (Equalizer B Q rl rr)))
    (x : Equalizer B Q rl rr) :
    chartBaseChangeEquiv I i hsurj hker ((1 : R ⧸ I) ⊗ₜ[R] x) = x.1 i := by
  show (evaluate B Q rl rr i).toLinearMap.quotKerEquivOfSurjective hsurj
      (Submodule.quotEquivOfEq _ _ hker.symm
        (TensorProduct.quotTensorEquivQuotSMul (Equalizer B Q rl rr) I
          ((1 : R ⧸ I) ⊗ₜ[R] x))) = x.1 i
  rw [show (1 : R ⧸ I) = Ideal.Quotient.mk I 1 from rfl,
    TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
  rfl

end ChartBaseChange

/-! ## The ambient coordinate map -/

section Ambient

variable {A : Type w} [CommRing A] [Algebra R A]
variable (p : ∀ i, A →ₐ[R] B i)

/-- Overlap compatibility of a family of ambient chart quotient maps. -/
def AmbientCompatibility : Prop :=
  ∀ (i j : ι) (a : A), rl i j (p i a) = rr i j (p j a)

variable {B Q rl rr p}

/-- The ambient coordinate map into the `n`-chart equalizer. -/
def ambientMap (hcompat : AmbientCompatibility B Q rl rr p) :
    A →ₐ[R] Equalizer B Q rl rr where
  toFun a := ⟨fun i => p i a, fun i j => hcompat i j a⟩
  map_one' := Subtype.ext (funext fun i => (p i).map_one)
  map_mul' _ _ := Subtype.ext (funext fun i => (p i).map_mul _ _)
  map_zero' := Subtype.ext (funext fun i => (p i).map_zero)
  map_add' _ _ := Subtype.ext (funext fun i => (p i).map_add _ _)
  commutes' r := Subtype.ext (funext fun i => (p i).commutes r)

@[simp]
theorem ambientMap_apply (hcompat : AmbientCompatibility B Q rl rr p) (a : A) (i : ι) :
    (ambientMap hcompat a).1 i = p i a :=
  rfl

@[simp]
theorem evaluate_ambientMap (hcompat : AmbientCompatibility B Q rl rr p) (a : A) (i : ι) :
    evaluate B Q rl rr i (ambientMap hcompat a) = p i a :=
  rfl

theorem ker_ambientMap (hcompat : AmbientCompatibility B Q rl rr p) :
    RingHom.ker (ambientMap hcompat).toRingHom = ⨅ i, RingHom.ker (p i).toRingHom := by
  ext a
  constructor
  · intro ha
    refine Submodule.mem_iInf _ |>.2 fun i => ?_
    have : (ambientMap hcompat a).1 i = 0 := by
      rw [show ambientMap hcompat a = 0 from ha]; rfl
    exact this
  · intro ha
    have h : ∀ i, p i a = 0 := fun i => (Submodule.mem_iInf _).1 ha i
    show ambientMap hcompat a = 0
    exact Subtype.ext (funext h)

/-- **The `n`-chart Milnor lifting criterion.**  If every chart element which
dies on all overlaps with a given finite set of charts can be lifted to the
ambient without disturbing those charts, then the ambient coordinate map onto
the equalizer is surjective. -/
theorem ambientMap_surjective_of_kernel_lifting [Fintype ι] [DecidableEq ι]
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hlift : ∀ (b : ι) (s : Finset ι) (c : B b),
      (∀ j ∈ s, rr j b c = 0) →
      ∃ a : A, (∀ j ∈ s, p j a = 0) ∧ p b a = c) :
    Function.Surjective (ambientMap hcompat) := by
  intro x
  have key : ∀ s : Finset ι, ∃ a : A, ∀ i ∈ s, p i a = x.1 i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert b s hb ih =>
        obtain ⟨a, ha⟩ := ih
        have hc : ∀ j ∈ s, rr j b (x.1 b - p b a) = 0 := by
          intro j hj
          rw [map_sub, ← compatible x j b, ← hcompat j b a, ha j hj, sub_self]
        obtain ⟨a', ha'zero, ha'⟩ := hlift b s (x.1 b - p b a) hc
        refine ⟨a + a', ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [map_add, ha', add_sub_cancel]
        · rw [map_add, ha i hi, ha'zero i hi, add_zero]
  obtain ⟨a, ha⟩ := key Finset.univ
  exact ⟨a, Subtype.ext (funext fun i => ha i (Finset.mem_univ i))⟩

/-- The chart evaluations of the equalizer are surjective as soon as the
ambient chart quotient maps are: every chart element is already the value of a
globally compatible family, namely the image of one of its ambient lifts. -/
theorem evaluate_surjective_of_ambient
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hp : ∀ i, Function.Surjective (p i)) (i : ι) :
    Function.Surjective (evaluate B Q rl rr i) := by
  intro b
  obtain ⟨a, ha⟩ := hp i b
  exact ⟨ambientMap hcompat a, ha⟩

/-- **The chart kernel of the `n`-chart equalizer.**  The ideal-theoretic
Milnor hypothesis is that an ambient element dying on chart `i` differs, by an
element of `I i · A`, from one dying on *every* chart. -/
theorem ker_evaluate_eq_smul (I : ι → Ideal R) (i : ι)
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hsurj : Function.Surjective (ambientMap hcompat))
    (hchart : ∀ r ∈ I i, algebraMap R (B i) r = 0)
    (hkernel : ∀ a : A, p i a = 0 →
      ∃ b ∈ I i • (⊤ : Submodule R A), ∀ j, p j (a - b) = 0) :
    LinearMap.ker (evaluate B Q rl rr i).toLinearMap =
      I i • (⊤ : Submodule R (Equalizer B Q rl rr)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, rfl⟩ := hsurj x
    have hpa : p i a = 0 := hx
    obtain ⟨b, hbmem, hb⟩ := hkernel a hpa
    have hzero : ambientMap hcompat (a - b) = 0 := by
      exact Subtype.ext (funext fun j => hb j)
    have hab : ambientMap hcompat a = ambientMap hcompat b := by
      have := congrArg (· + ambientMap hcompat b) hzero
      simpa [map_sub, sub_add_cancel] using! this
    rw [hab]
    refine Submodule.smul_induction_on hbmem ?_ ?_
    · intro r hr c _
      have : ambientMap hcompat (r • c) = r • ambientMap hcompat c := by
        simp [Algebra.smul_def, map_mul]
      rw [this]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
  · rw [Submodule.smul_le]
    intro r hr x _
    show (r • x).1 i = 0
    have : (r • x).1 i = algebraMap R (B i) r * x.1 i := by
      rw [Algebra.smul_def]; rfl
    rw [this, hchart r hr, zero_mul]

end Ambient

end FamilyChartEqualizer

end VasiuICM
