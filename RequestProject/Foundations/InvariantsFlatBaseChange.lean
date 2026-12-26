import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# Invariants of finitely many endomorphisms commute with flat base change

For `R`-linear maps `ρ i : A → A` (`i` in a finite type) and a flat `R`-module `B`, the common fixed
submodule of the `ρ i ⊗ B` is the image of (fixed submodule of the `ρ i`) ⊗ `B`, and that map is
injective (`range_lTensor_fixed`, `injective_lTensor_fixed`). Step (B1) of OPEN-10 (base change of
level quotients along a flat map of DVRs).
-/

namespace VasiuICM.Foundations

open TensorProduct

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {ι : Type*} (ρ : ι → A →ₗ[R] A)

/-- The submodule of elements fixed by every `ρ i`. -/
def fixed : Submodule R A := ⨅ i, LinearMap.ker (ρ i - LinearMap.id)

theorem mem_fixed {x : A} : x ∈ fixed ρ ↔ ∀ i, ρ i x = x := by
  simp [fixed, sub_eq_zero]

theorem fixed_eq_ker_pi : fixed ρ = LinearMap.ker (LinearMap.pi fun i => ρ i - LinearMap.id) := by
  rw [fixed, LinearMap.ker_pi]

variable [Module.Flat R B]

theorem injective_lTensor_fixed : Function.Injective ((fixed ρ).subtype.lTensor B) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective

omit [Module.Flat R B] in
/-- Evaluating `B ⊗ (ι → A)` at a coordinate after `lTensor` of a `pi` map. -/
theorem piRight_lTensor_pi [Fintype ι] [DecidableEq ι] (g : ι → A →ₗ[R] A) (x : B ⊗[R] A) :
    TensorProduct.piRight R R B (fun _ : ι => A) ((LinearMap.pi g).lTensor B x) = fun i => (g i).lTensor B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul b a => ext j; simp [TensorProduct.piRightHom_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]; rfl

/-- **Fixed points of `ρ ⊗ B` are `(fixed points of ρ) ⊗ B`**, for finitely many `ρ i`. -/
theorem range_lTensor_fixed [Finite ι] :
    LinearMap.range ((fixed ρ).subtype.lTensor B) = fixed (fun i => (ρ i).lTensor B) := by
  classical
  haveI := Fintype.ofFinite ι
  have hex : Function.Exact (fixed ρ).subtype (LinearMap.pi fun i => ρ i - LinearMap.id) := by
    rw [fixed_eq_ker_pi]; exact LinearMap.exact_subtype_ker_map _
  have hexB := Module.Flat.lTensor_exact B hex
  rw [← LinearMap.exact_iff.1 hexB]
  ext x
  rw [LinearMap.mem_ker, mem_fixed]
  have hinj := (TensorProduct.piRight R R B (fun _ : ι => A)).injective
  have key : (LinearMap.lTensor B (LinearMap.pi fun i => ρ i - LinearMap.id)) x = 0 ↔
      ∀ i, (ρ i - LinearMap.id).lTensor B x = 0 := by
    rw [← (TensorProduct.piRight R R B (fun _ : ι => A)).map_eq_zero_iff, piRight_lTensor_pi]
    exact funext_iff
  rw [key]
  refine forall_congr' fun i => ?_
  rw [LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

omit [Module.Flat R B] in
/-- The image of the fixed submodule is fixed, for any family. -/
theorem range_lTensor_fixed_le :
    LinearMap.range ((fixed ρ).subtype.lTensor B) ≤ fixed (fun i => (ρ i).lTensor B) := by
  rintro _ ⟨y, rfl⟩
  rw [mem_fixed]
  intro i
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  congr 2
  ext ⟨a, ha⟩
  exact (mem_fixed ρ).1 ha i

omit [Module.Flat R B] in
/-- Every element of `B ⊗ A` comes from `B ⊗ span S` for a finite `S`. -/
theorem exists_finset_mem_range (x : B ⊗[R] A) :
    ∃ S : Finset A, x ∈ LinearMap.range ((Submodule.span R (S : Set A)).subtype.lTensor B) := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, zero_mem _⟩
  | tmul b a =>
    refine ⟨{a}, ⟨b ⊗ₜ ⟨a, Submodule.subset_span (by simp)⟩, ?_⟩⟩
    simp
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    refine ⟨S ∪ T, add_mem ?_ ?_⟩
    · have hle : Submodule.span R (S : Set A) ≤ Submodule.span R ((S ∪ T : Finset A) : Set A) :=
        Submodule.span_mono (by simp)
      obtain ⟨z, rfl⟩ := hS
      refine ⟨(Submodule.inclusion hle).lTensor B z, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl
    · have hle : Submodule.span R (T : Set A) ≤ Submodule.span R ((S ∪ T : Finset A) : Set A) :=
        Submodule.span_mono (by simp)
      obtain ⟨z, rfl⟩ := hT
      refine ⟨(Submodule.inclusion hle).lTensor B z, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl

section Profinite

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (σ : H →* Module.End R A) (hstab : ∀ a : A, IsOpen {h : H | σ h a = a})

/-- The stabiliser of `a` as a subgroup. -/
def stab (a : A) : Subgroup H where
  carrier := {h | σ h a = a}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_setOf_eq, map_mul, Module.End.mul_apply] at *
    rw [hh, hg]
  inv_mem' {h} hh := by
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← hh]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- The submodule spanned by the translates of `S`. -/
def orbitSpan (S : Finset A) : Submodule R A :=
  Submodule.span R (Set.range fun p : H × S => σ p.1 p.2)

theorem orbitSpan_stable (S : Finset A) (h : H) : orbitSpan σ S ≤ (orbitSpan σ S).comap (σ h) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨g, a⟩, rfl⟩
  show σ h (σ g a) ∈ orbitSpan σ S
  rw [← Module.End.mul_apply, ← map_mul]
  exact Submodule.subset_span ⟨⟨h * g, a⟩, rfl⟩

theorem span_le_orbitSpan (S : Finset A) : Submodule.span R (S : Set A) ≤ orbitSpan σ S :=
  Submodule.span_le.2 fun a ha => Submodule.subset_span ⟨⟨1, ⟨a, ha⟩⟩, by simp⟩

/-- The restriction of `σ h` to the orbit span. -/
def res (S : Finset A) (h : H) : orbitSpan σ S →ₗ[R] orbitSpan σ S :=
  (σ h).restrict (orbitSpan_stable σ S h)

theorem subtype_comp_res (S : Finset A) (h : H) :
    (orbitSpan σ S).subtype ∘ₗ res σ S h = σ h ∘ₗ (orbitSpan σ S).subtype := rfl

include hstab in
/-- Only finitely many restrictions occur. -/
theorem finite_range_res (S : Finset A) : (Set.range (res σ S)).Finite := by
  classical
  let U : Subgroup H := ⨅ a ∈ S, stab σ a
  have hU : IsOpen (U : Set H) := by
    have : (U : Set H) = ⋂ a ∈ S, {h : H | σ h a = a} := by
      ext h; simp [U, stab, Subgroup.mem_iInf]
    rw [this]; exact isOpen_biInter_finset fun a _ => hstab a
  haveI : Finite (H ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  haveI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N := U.normalCore
  haveI : Finite (H ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range fun q : H ⧸ N => res σ S q.out).subset ?_
  rintro _ ⟨h, rfl⟩
  refine ⟨(h : H ⧸ N), ?_⟩
  obtain ⟨⟨c, hcN⟩, hceq⟩ := QuotientGroup.mk_out_eq_mul N h
  show res σ S (QuotientGroup.mk (s := N) h).out = res σ S h
  rw [hceq]
  apply LinearMap.ext
  rintro ⟨p, hp⟩
  apply Subtype.ext
  change σ (h * c) p = σ h p
  have hEq : Set.EqOn (σ (h * c)) (σ h) (Set.range fun p : H × S => σ p.1 p.2) := by
    rintro _ ⟨⟨g, ⟨a, ha⟩⟩, rfl⟩
    simp only
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    have hcg : g⁻¹ * c * g ∈ U := Subgroup.normalCore_le U
      (by simpa [mul_assoc] using (Subgroup.normalCore_normal U).conj_mem c hcN g⁻¹)
    have : g⁻¹ * c * g ∈ stab σ a := (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hcg a) ha)
    have h2 : h * c * g = h * g * (g⁻¹ * c * g) := by group
    rw [h2, map_mul, Module.End.mul_apply]
    exact congrArg _ this
  exact LinearMap.eqOn_span' hEq hp

variable [Module.Flat R B]

include hstab in
/-- **Invariants of a group acting with open stabilisers commute with flat base change.** For a
compact topological group `H` acting `R`-linearly on `A` with open stabilisers and a flat `R`-module `B`,
the `H`-fixed elements of `B ⊗ A` are the image of `B ⊗ A^H`. -/
theorem range_lTensor_fixed_of_isOpen :
    LinearMap.range ((fixed fun h => σ h).subtype.lTensor B) = fixed (fun h => (σ h).lTensor B) := by
  refine le_antisymm (range_lTensor_fixed_le _) ?_
  intro x hx
  obtain ⟨S, y, rfl⟩ := exists_finset_mem_range x
  set P := orbitSpan σ S
  let y' := (Submodule.inclusion (span_le_orbitSpan σ S)).lTensor B y
  have hy' : P.subtype.lTensor B y' = (Submodule.span R (S : Set A)).subtype.lTensor B y := by
    simp only [y']; rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl
  haveI : Finite (Set.range (res σ S)) := (finite_range_res σ hstab S).to_subtype
  let ρ' : Set.range (res σ S) → P →ₗ[R] P := fun φ => φ.1
  have hPinj : Function.Injective (P.subtype.lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hfix : y' ∈ fixed fun φ => (ρ' φ).lTensor B := by
    rw [mem_fixed]
    rintro ⟨_, ⟨h, rfl⟩⟩
    apply hPinj
    show (P.subtype.lTensor B) ((res σ S h).lTensor B y') = _
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, subtype_comp_res, LinearMap.lTensor_comp,
      LinearMap.comp_apply, hy']
    exact (mem_fixed _).1 hx h
  rw [← range_lTensor_fixed ρ'] at hfix
  obtain ⟨z, hz⟩ := hfix
  have hle : ∀ p ∈ fixed ρ', P.subtype p ∈ fixed fun h => σ h := by
    intro p hp
    rw [mem_fixed] at hp ⊢
    intro h
    have := hp ⟨res σ S h, h, rfl⟩
    exact congrArg Subtype.val this
  let φ : fixed ρ' →ₗ[R] fixed fun h => σ h :=
    LinearMap.codRestrict _ (P.subtype ∘ₗ (fixed ρ').subtype) fun p => hle p.1 p.2
  refine ⟨φ.lTensor B z, ?_⟩
  rw [← hy', ← hz, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp]
  rfl

end Profinite

end VasiuICM.Foundations
