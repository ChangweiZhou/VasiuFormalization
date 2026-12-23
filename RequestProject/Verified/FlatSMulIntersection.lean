import Mathlib

/-!
# Flat modules turn intersections of ideals into intersections of submodules

For an arbitrary module `M` over a commutative ring `R` and ideals `I`, `J` one
always has `(I ⊓ J) • (⊤ : Submodule R M) ≤ I • ⊤ ⊓ J • ⊤`, and the inclusion
is strict in general.  This file proves that the inclusion is an **equality**
whenever `M` is flat:

* `Module.Flat.inf_smul_top` — `(I ⊓ J) • ⊤ = I • ⊤ ⊓ J • ⊤`;
* `Module.Flat.finsetInf_smul_top`, `Module.Flat.iInf_smul_top` — the finite
  and finite-index versions;
* `Module.Flat.iInf_smul_top_eq_bot` — an exhaustive closed cover of `Spec R`,
  `⨅ i, I i = ⊥`, remains exhaustive after passing to the module: the chart
  submodules `I i • ⊤` of a flat module still intersect in `⊥`;
* `Module.Flat.smul_top_distributive` — the distributivity law used by the
  `n`-fold patching theorem transports from the ideals to the submodules
  `I i • ⊤`.

These are exactly the inputs needed to run `n`-chart Milnor patching for
modules (see `RequestProject/Verified/FamilyModulePatching.lean`).

The flatness hypothesis is necessary:
`RequestProject/Concrete/FlatSMulIntersectionSharpness.lean` exhibits a module
over a square-zero extension and two ideals meeting only in zero whose chart
submodules meet nontrivially.

The proof of the main lemma is the standard one.  Writing
`μ_f : P ⊗[R] M → M` for the map induced by a linear form `f : P →ₗ[R] R`, one
has `range μ_f = (range f) • ⊤`, and flatness says that `μ` of an ideal
inclusion is injective.  Given `x ∈ I • ⊤ ⊓ J • ⊤`, lift it to `u ∈ I ⊗ M` and
`v ∈ J ⊗ M`; injectivity of `μ` for `I ⊔ J` forces `u` and `v` to have the same
image in `(I ⊔ J) ⊗ M`, hence `u` dies in `((I ⊔ J)/J) ⊗ M`.  Right exactness of
the tensor product applied to `I ⊓ J → I ↠ (I ⊔ J)/J` then produces a preimage
of `u` in `(I ⊓ J) ⊗ M`, so `x ∈ (I ⊓ J) • ⊤`.
-/

open TensorProduct LinearMap

namespace VasiuICM

namespace FlatSMul

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The map `P ⊗[R] M → M` induced by a linear form `f : P →ₗ[R] R`. -/
noncomputable def mu (M : Type*) [AddCommGroup M] [Module R M] {P : Type*} [AddCommGroup P]
    [Module R P] (f : P →ₗ[R] R) : P ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ LinearMap.rTensor M f

@[simp]
theorem mu_tmul {P : Type*} [AddCommGroup P] [Module R P] (f : P →ₗ[R] R) (p : P) (m : M) :
    mu M f (p ⊗ₜ m) = f p • m := by simp [mu]

theorem mu_comp {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : P →ₗ[R] R) (g : Q →ₗ[R] P) :
    mu M f ∘ₗ LinearMap.rTensor M g = mu M (f ∘ₗ g) := by
  simp [mu, LinearMap.comp_assoc, ← LinearMap.rTensor_comp]

/-- The image of `μ_f` is the submodule of `M` spanned by the ideal `range f`. -/
theorem range_mu {P : Type*} [AddCommGroup P] [Module R P] (f : P →ₗ[R] R) :
    LinearMap.range (mu M f) = (LinearMap.range f) • (⊤ : Submodule R M) := by
  apply le_antisymm
  · rw [LinearMap.range_le_iff_comap]
    ext t
    simp only [Submodule.mem_comap, Submodule.mem_top, iff_true]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p m => exact Submodule.smul_mem_smul ⟨p, rfl⟩ Submodule.mem_top
    | add x y hx hy => simpa using! Submodule.add_mem _ hx hy
  · rw [Submodule.smul_le]
    rintro r ⟨p, rfl⟩ m -
    exact ⟨p ⊗ₜ m, by simp [mu]⟩

theorem range_mu_subtype (I : Ideal R) :
    LinearMap.range (mu M I.subtype) = I • (⊤ : Submodule R M) := by
  rw [range_mu, Submodule.range_subtype]

/-- Flatness of `M`, restated: `I ⊗[R] M → M` is injective for every ideal. -/
theorem mu_injective [Module.Flat R M] (I : Ideal R) : Function.Injective (mu M I.subtype) :=
  (TensorProduct.lid R M).injective.comp
    (Module.Flat.iff_rTensor_injective'.mp (inferInstance : Module.Flat R M) I)

end FlatSMul

end VasiuICM

open VasiuICM.FlatSMul

namespace Module.Flat

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Flat modules preserve intersections of ideals.**  For a flat module `M`
and ideals `I`, `J` of `R`, the chart submodules `I • ⊤` and `J • ⊤` intersect
exactly in the chart submodule of `I ⊓ J`. -/
theorem inf_smul_top [Module.Flat R M] (I J : Ideal R) :
    (I ⊓ J) • (⊤ : Submodule R M) = I • ⊤ ⊓ J • ⊤ := by
  refine le_antisymm (le_inf (Submodule.smul_mono_left inf_le_left)
      (Submodule.smul_mono_left inf_le_right)) ?_
  rintro x ⟨hxI, hxJ⟩
  obtain ⟨u, hu⟩ : x ∈ LinearMap.range (mu M I.subtype) := by rw [range_mu_subtype]; exact hxI
  obtain ⟨v, hv⟩ : x ∈ LinearMap.range (mu M J.subtype) := by rw [range_mu_subtype]; exact hxJ
  set iI : I →ₗ[R] ↥(I ⊔ J) := Submodule.inclusion le_sup_left with hiI
  set iJ : J →ₗ[R] ↥(I ⊔ J) := Submodule.inclusion le_sup_right with hiJ
  have hcI : (I ⊔ J).subtype ∘ₗ iI = I.subtype := rfl
  have hcJ : (I ⊔ J).subtype ∘ₗ iJ = J.subtype := rfl
  -- `u` and `v` have the same image in `(I ⊔ J) ⊗ M`, by flatness
  have key : LinearMap.rTensor M iI u = LinearMap.rTensor M iJ v := by
    apply mu_injective (M := M) (I ⊔ J)
    have e1 := congrArg (fun L => L u) (mu_comp (M := M) ((I ⊔ J).subtype) iI)
    have e2 := congrArg (fun L => L v) (mu_comp (M := M) ((I ⊔ J).subtype) iJ)
    simp only [LinearMap.comp_apply, hcI, hcJ] at e1 e2
    rw [e1, e2, hu, hv]
  set J' : Submodule R ↥(I ⊔ J) := Submodule.comap (I ⊔ J).subtype J with hJ'
  set g : I →ₗ[R] (↥(I ⊔ J) ⧸ J') := J'.mkQ ∘ₗ iI with hg
  have hg0 : J'.mkQ ∘ₗ iJ = 0 := by
    ext y
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    exact y.2
  set incl : ↥(Submodule.comap I.subtype J) →ₗ[R] ↥I := (Submodule.comap I.subtype J).subtype
    with hincl
  -- `I ⊓ J → I ↠ (I ⊔ J)/J` is exact
  have hexact : Function.Exact incl g := by
    intro y
    constructor
    · intro hy
      simp only [hg, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      simp only [hg, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact w.2
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective J' y
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp k.2
    refine ⟨⟨a, ha⟩, ?_⟩
    simp only [hg, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    have hmem : (a : R) - (k : R) ∈ J := by
      have h : (a : R) - (k : R) = -b := by rw [← hab]; ring
      rw [h]; exact J.neg_mem hb
    exact hmem
  have hgu : LinearMap.rTensor M g u = 0 := by
    have hcomp : LinearMap.rTensor M g u
        = LinearMap.rTensor M J'.mkQ (LinearMap.rTensor M iI u) := by
      rw [hg, LinearMap.rTensor_comp]; rfl
    rw [hcomp, key, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hg0]
    simp
  obtain ⟨w, hw⟩ := (_root_.rTensor_exact M hexact hsurj u).mp hgu
  have hx : x = mu M (I.subtype ∘ₗ incl) w := by
    rw [← mu_comp, LinearMap.comp_apply, hw, hu]
  have hrange : LinearMap.range (I.subtype ∘ₗ incl) = J ⊓ I := by
    rw [LinearMap.range_comp, hincl, Submodule.range_subtype, Submodule.map_comap_subtype]
    exact inf_comm _ _
  have hmem : x ∈ LinearMap.range (mu M (I.subtype ∘ₗ incl)) := ⟨w, hx.symm⟩
  rw [range_mu, hrange] at hmem
  rwa [inf_comm]

/-- The `Finset.inf` version of `Module.Flat.inf_smul_top`. -/
theorem finsetInf_smul_top [Module.Flat R M] {ι : Type*} (I : ι → Ideal R) (s : Finset ι) :
    (s.inf I) • (⊤ : Submodule R M) = s.inf fun i => I i • (⊤ : Submodule R M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [Finset.inf_insert, Finset.inf_insert, inf_smul_top, ih]

/-- The bounded-infimum version of `Module.Flat.inf_smul_top`. -/
theorem biInf_smul_top [Module.Flat R M] {ι : Type*} (I : ι → Ideal R) (s : Finset ι) :
    (⨅ i ∈ s, I i) • (⊤ : Submodule R M) = ⨅ i ∈ s, (I i • (⊤ : Submodule R M)) := by
  rw [← Finset.inf_eq_iInf, ← Finset.inf_eq_iInf, finsetInf_smul_top]

/-- The finite-index version of `Module.Flat.inf_smul_top`. -/
theorem iInf_smul_top [Module.Flat R M] {ι : Type*} [Fintype ι] (I : ι → Ideal R) :
    (⨅ i, I i) • (⊤ : Submodule R M) = ⨅ i, (I i • (⊤ : Submodule R M)) := by
  classical
  have h := biInf_smul_top (M := M) I Finset.univ
  simpa using! h

/-- **An exhaustive closed cover stays exhaustive on a flat module.**  If the
ideals `I i` of a finite family intersect in `⊥`, then so do the chart
submodules `I i • ⊤` of a flat module `M`. -/
theorem iInf_smul_top_eq_bot [Module.Flat R M] {ι : Type*} [Fintype ι] (I : ι → Ideal R)
    (hbot : ⨅ i, I i = ⊥) : ⨅ i, (I i • (⊤ : Submodule R M)) = ⊥ := by
  rw [← iInf_smul_top (M := M) I, hbot, Submodule.bot_smul]

/-- **Transport of the distributivity law.**  If a family of ideals satisfies
the distributivity law used by `n`-fold patching, so does the family of chart
submodules `I i • ⊤` of a flat module. -/
theorem smul_top_distributive [Module.Flat R M] {ι : Type*} (I : ι → Ideal R)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (a : ι) (s : Finset ι) :
    (⨅ i ∈ s, (I i • (⊤ : Submodule R M))) ⊔ (I a • (⊤ : Submodule R M))
      = ⨅ i ∈ s, ((I i • (⊤ : Submodule R M)) ⊔ (I a • (⊤ : Submodule R M))) := by
  have hsup : ∀ i : ι, (I i ⊔ I a) • (⊤ : Submodule R M)
      = (I i • (⊤ : Submodule R M)) ⊔ (I a • (⊤ : Submodule R M)) := fun i => Submodule.sup_smul _ _ _
  calc (⨅ i ∈ s, (I i • (⊤ : Submodule R M))) ⊔ (I a • (⊤ : Submodule R M))
      = ((⨅ i ∈ s, I i) ⊔ I a) • (⊤ : Submodule R M) := by
        rw [Submodule.sup_smul, biInf_smul_top]
    _ = (⨅ i ∈ s, (I i ⊔ I a)) • (⊤ : Submodule R M) := by rw [hdist a s]
    _ = ⨅ i ∈ s, ((I i ⊔ I a) • (⊤ : Submodule R M)) := biInf_smul_top _ _
    _ = ⨅ i ∈ s, ((I i • (⊤ : Submodule R M)) ⊔ (I a • (⊤ : Submodule R M))) := by
        simp only [hsup]

end Module.Flat
