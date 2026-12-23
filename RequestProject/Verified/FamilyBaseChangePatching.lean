import RequestProject.Verified.FamilyModulePatching
import RequestProject.Verified.FamilyFlatJointInjectivity

/-!
# `n`-chart patching in the base-change presentation

`RequestProject/Verified/FamilyModulePatching.lean` proves `n`-chart Milnor
patching for a module `M` in the *quotient* presentation of its chart base
changes, i.e. for the submodules `N i = I i • ⊤` and the quotients
`M ⧸ (I i • ⊤)`.  Every consumer in the descent, however, meets the chart base
changes in their *tensor* presentation `(R ⧸ I i) ⊗[R] M`, with the chart
element of `m : M` given by `(1 : R ⧸ I i) ⊗ₜ m`.

This file transports the patching theorem to that presentation:

* `quotFactor` — the canonical `R`-linear map `R ⧸ I → R ⧸ J` for `I ≤ J`;
* `overlapLeft`, `overlapRight` — the two comparison maps of a chart base
  change into the overlap base change `(R ⧸ (I i ⊔ I j)) ⊗[R] M`;
* `quotTensorEquivQuotSMul_overlapLeft`, `…_overlapRight` — the two
  presentations agree: the canonical equivalence
  `(R ⧸ I) ⊗[R] M ≃ M ⧸ (I • ⊤)` intertwines `overlapLeft`/`overlapRight`
  with the quotient projections;
* `exists_tmul_of_compatible` — **the patching theorem in the base-change
  presentation**: over a finite family of ideals satisfying the distributivity
  law of `n`-fold patching, a family of chart base-change elements agreeing on
  every pairwise overlap is `(1 ⊗ₜ ·)` of a single element of a flat module
  `M`;
* `exists_unique_tmul_of_compatible` — with an exhaustive closed cover
  `⨅ i, I i = ⊥` that element is unique.

Only the distributivity law is needed for existence; exhaustiveness is what
makes the representative unique.  Both hypotheses are conditions on the base
ring alone.
-/

namespace VasiuICM

namespace FamilyBaseChangePatching

open scoped TensorProduct

universe u v w

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The canonical `R`-linear map `R ⧸ I → R ⧸ J` attached to `I ≤ J`. -/
def quotFactor {I J : Ideal R} (h : I ≤ J) : (R ⧸ I) →ₗ[R] (R ⧸ J) :=
  Submodule.mapQ _ _ LinearMap.id (by simpa using! h)

@[simp]
theorem quotFactor_mk {I J : Ideal R} (h : I ≤ J) (r : R) :
    quotFactor h (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := rfl

/-- The canonical projection between the chart quotients of `M` attached to
`I ≤ J`. -/
def smulProj (M : Type v) [AddCommGroup M] [Module R M] {I J : Ideal R} (h : I ≤ J) :
    (M ⧸ I • (⊤ : Submodule R M)) →ₗ[R] (M ⧸ J • (⊤ : Submodule R M)) :=
  Submodule.mapQ _ _ LinearMap.id (by
    refine le_trans ?_ (Submodule.smul_mono h le_rfl)
    simp)

@[simp]
theorem smulProj_mk (M : Type v) [AddCommGroup M] [Module R M] {I J : Ideal R} (h : I ≤ J)
    (x : M) :
    smulProj M h (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x : M ⧸ J • (⊤ : Submodule R M)) := rfl

variable {ι : Type w}

/-- Comparison of the `i`-th chart base change with the `(i, j)` overlap base
change. -/
def overlapLeft (I : ι → Ideal R) (M : Type v) [AddCommGroup M] [Module R M] (i j : ι) :
    (R ⧸ I i) ⊗[R] M →ₗ[R] (R ⧸ (I i ⊔ I j)) ⊗[R] M :=
  LinearMap.rTensor M (quotFactor le_sup_left)

/-- Comparison of the `j`-th chart base change with the `(i, j)` overlap base
change. -/
def overlapRight (I : ι → Ideal R) (M : Type v) [AddCommGroup M] [Module R M] (i j : ι) :
    (R ⧸ I j) ⊗[R] M →ₗ[R] (R ⧸ (I i ⊔ I j)) ⊗[R] M :=
  LinearMap.rTensor M (quotFactor le_sup_right)

@[simp]
theorem overlapLeft_tmul (I : ι → Ideal R) (i j : ι) (r : R) (m : M) :
    overlapLeft I M i j (Ideal.Quotient.mk (I i) r ⊗ₜ[R] m) =
      Ideal.Quotient.mk (I i ⊔ I j) r ⊗ₜ[R] m := rfl

@[simp]
theorem overlapRight_tmul (I : ι → Ideal R) (i j : ι) (r : R) (m : M) :
    overlapRight I M i j (Ideal.Quotient.mk (I j) r ⊗ₜ[R] m) =
      Ideal.Quotient.mk (I i ⊔ I j) r ⊗ₜ[R] m := rfl

@[simp]
theorem overlapLeft_one_tmul (I : ι → Ideal R) (i j : ι) (m : M) :
    overlapLeft I M i j ((1 : R ⧸ I i) ⊗ₜ[R] m) =
      (1 : R ⧸ (I i ⊔ I j)) ⊗ₜ[R] m := rfl

@[simp]
theorem overlapRight_one_tmul (I : ι → Ideal R) (i j : ι) (m : M) :
    overlapRight I M i j ((1 : R ⧸ I j) ⊗ₜ[R] m) =
      (1 : R ⧸ (I i ⊔ I j)) ⊗ₜ[R] m := rfl

/-- The chart family of a *global* element is automatically compatible on all
pairwise overlaps. -/
theorem overlap_one_tmul_eq (I : ι → Ideal R) (i j : ι) (m : M) :
    overlapLeft I M i j ((1 : R ⧸ I i) ⊗ₜ[R] m) =
      overlapRight I M i j ((1 : R ⧸ I j) ⊗ₜ[R] m) := rfl

/-- The canonical equivalence `(R ⧸ I) ⊗[R] M ≃ M ⧸ (I • ⊤)` intertwines the
left overlap comparison with the quotient projection. -/
theorem quotTensorEquivQuotSMul_overlapLeft (I : ι → Ideal R) (i j : ι)
    (x : (R ⧸ I i) ⊗[R] M) :
    TensorProduct.quotTensorEquivQuotSMul M (I i ⊔ I j) (overlapLeft I M i j x) =
      smulProj M (le_sup_left : I i ≤ I i ⊔ I j)
        (TensorProduct.quotTensorEquivQuotSMul M (I i) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul q m =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [overlapLeft_tmul, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
        TensorProduct.quotTensorEquivQuotSMul_mk_tmul, smulProj_mk]
  | add x y hx hy => simp [hx, hy]

/-- The canonical equivalence `(R ⧸ I) ⊗[R] M ≃ M ⧸ (I • ⊤)` intertwines the
right overlap comparison with the quotient projection. -/
theorem quotTensorEquivQuotSMul_overlapRight (I : ι → Ideal R) (i j : ι)
    (x : (R ⧸ I j) ⊗[R] M) :
    TensorProduct.quotTensorEquivQuotSMul M (I i ⊔ I j) (overlapRight I M i j x) =
      smulProj M (le_sup_right : I j ≤ I i ⊔ I j)
        (TensorProduct.quotTensorEquivQuotSMul M (I j) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul q m =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [overlapRight_tmul, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
        TensorProduct.quotTensorEquivQuotSMul_mk_tmul, smulProj_mk]
  | add x y hx hy => simp [hx, hy]

/-- A family of chart base-change elements agreeing on the pairwise overlaps
is a compatible family of chartwise classes in the sense of
`FamilyModulePatching.Compatible`. -/
theorem compatible_of_overlap_eq (I : ι → Ideal R)
    (x : ∀ i, (R ⧸ I i) ⊗[R] M)
    (hx : ∀ i j, overlapLeft I M i j (x i) = overlapRight I M i j (x j)) :
    (fun i => TensorProduct.quotTensorEquivQuotSMul M (I i) (x i)) ∈
      FamilyModulePatching.Compatible (fun i => I i • (⊤ : Submodule R M)) := by
  intro i j
  obtain ⟨a, ha⟩ :=
    Submodule.Quotient.mk_surjective (I i • (⊤ : Submodule R M))
      (TensorProduct.quotTensorEquivQuotSMul M (I i) (x i))
  obtain ⟨b, hb⟩ :=
    Submodule.Quotient.mk_surjective (I j • (⊤ : Submodule R M))
      (TensorProduct.quotTensorEquivQuotSMul M (I j) (x j))
  have hkey :
      (Submodule.Quotient.mk a : M ⧸ (I i ⊔ I j) • (⊤ : Submodule R M)) =
        Submodule.Quotient.mk b := by
    have h := congrArg (TensorProduct.quotTensorEquivQuotSMul M (I i ⊔ I j)) (hx i j)
    rw [quotTensorEquivQuotSMul_overlapLeft, quotTensorEquivQuotSMul_overlapRight,
      ← ha, ← hb, smulProj_mk, smulProj_mk] at h
    exact h
  have hmem : a - b ∈ (I i ⊔ I j) • (⊤ : Submodule R M) :=
    (Submodule.Quotient.eq _).mp hkey
  rw [Submodule.sup_smul] at hmem
  show FamilyModulePatching.toOverlapLeft (fun i => I i • (⊤ : Submodule R M)) i j
        (TensorProduct.quotTensorEquivQuotSMul M (I i) (x i)) =
      FamilyModulePatching.toOverlapRight (fun i => I i • (⊤ : Submodule R M)) i j
        (TensorProduct.quotTensorEquivQuotSMul M (I j) (x j))
  rw [← ha, ← hb, FamilyModulePatching.toOverlapLeft_mk,
    FamilyModulePatching.toOverlapRight_mk, Submodule.Quotient.eq]
  exact hmem

/-- **`n`-chart Milnor patching in the base-change presentation.**  Let `M` be
a flat module over a finite family of ideals `I i` satisfying the
distributivity law of `n`-fold patching.  Then every family of chart
base-change elements `x i : (R ⧸ I i) ⊗[R] M` agreeing on all pairwise
overlaps is the chart family of a single element of `M`. -/
theorem exists_tmul_of_compatible [Fintype ι] [Module.Flat R M] (I : ι → Ideal R)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (x : ∀ i, (R ⧸ I i) ⊗[R] M)
    (hx : ∀ i j, overlapLeft I M i j (x i) = overlapRight I M i j (x j)) :
    ∃ z : M, ∀ i, (1 : R ⧸ I i) ⊗ₜ[R] z = x i := by
  obtain ⟨z, hz⟩ :=
    FamilyModulePatching.fromBase_surjective_of_distributive
      (fun i => I i • (⊤ : Submodule R M))
      (Module.Flat.smul_top_distributive I hdist)
      ⟨fun i => TensorProduct.quotTensorEquivQuotSMul M (I i) (x i),
        compatible_of_overlap_eq I x hx⟩
  refine ⟨z, fun i => ?_⟩
  apply (TensorProduct.quotTensorEquivQuotSMul M (I i)).injective
  have hzi : (Submodule.Quotient.mk z : M ⧸ I i • (⊤ : Submodule R M)) =
      TensorProduct.quotTensorEquivQuotSMul M (I i) (x i) :=
    congrFun (congrArg Subtype.val hz) i
  have h1 : ((1 : R) : R ⧸ I i) = (1 : R ⧸ I i) := rfl
  calc TensorProduct.quotTensorEquivQuotSMul M (I i) ((1 : R ⧸ I i) ⊗ₜ[R] z)
      = Submodule.Quotient.mk ((1 : R) • z) := by
        rw [← h1]
        exact TensorProduct.quotTensorEquivQuotSMul_mk_tmul (I i) 1 z
    _ = Submodule.Quotient.mk z := by rw [one_smul]
    _ = TensorProduct.quotTensorEquivQuotSMul M (I i) (x i) := hzi

/-- The patched representative is unique over an exhaustive closed cover. -/
theorem exists_unique_tmul_of_compatible [Fintype ι] [Module.Flat R M] (I : ι → Ideal R)
    (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (x : ∀ i, (R ⧸ I i) ⊗[R] M)
    (hx : ∀ i j, overlapLeft I M i j (x i) = overlapRight I M i j (x j)) :
    ∃! z : M, ∀ i, (1 : R ⧸ I i) ⊗ₜ[R] z = x i := by
  obtain ⟨z, hz⟩ := exists_tmul_of_compatible I hdist x hx
  refine ⟨z, hz, fun w hw => ?_⟩
  exact FamilyFlatDescent.eq_of_forall_one_tmul_eq I hbot
    (fun i => (hw i).trans (hz i).symm)

end FamilyBaseChangePatching

end VasiuICM
