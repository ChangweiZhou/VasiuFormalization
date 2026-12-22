/- Exact narrow donor adaptation from ChangweiZhou/arithmetic-cohomology
commit 03b36f2e8cb87677f89b0db236195dbfa1380832, RequestProject/ClosedImmersion/AffineLocalization.lean.
Git blob 5e968be2bbf73d7f46c3c98ab655f08b7d6904b1; original SHA256 200e6bdf5db0fafa86148eb89002167b63837625d81258704b4182102e0c045b.
Original comments and notices retained. Adaptations: module/public wrappers removed;
imports remapped within this bounded affine-localization closure; all source
heartbeat overrides removed. AffineDenominators additionally replaces Away.surj
with native IsLocalizedModule.surj and its powers witness. No all-degree
cohomology or base-change conclusion is imported. -/
/-
Copyright (c) 2026. Released under the Apache 2.0 license.
Scoped backport from Mathlib commit 27726143a646b39b10712b9078ce7506744777b4.
Original authors: Andrew Yang, Jujian Zhang, Christian Merten.
-/

import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.Topology.Sets.OpenCover

/-! Localization comparison lemmas used by the affine pushforward construction. -/
noncomputable section
open CategoryTheory

section
variable {R : Type*} [CommSemiring R] (S : Submonoid R)
variable {M M' M'' : Type*} [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid M'']
variable [Module R M] [Module R M'] [Module R M'']
variable (f : M →ₗ[R] M') [IsLocalizedModule S f]
namespace IsLocalizedModule
end IsLocalizedModule
end

section
variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid M] [Module R M] (S : Submonoid R)
end

namespace IsLocalizedModule.Away

variable {R : Type*} [CommSemiring R] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] {f : M →ₗ[R] N} {r : R}

lemma mk (h₁ : IsUnit (algebraMap R (Module.End R N) r))
    (h₂ : ∀ (x : N), ∃ (n : ℕ) (y : M), r ^ n • x = f y)
    (h₃ : ∀ (x y : M), f x = f y → ∃ (n : ℕ), r ^ n • x = r ^ n • y) :
    IsLocalizedModule.Away r f where
  map_units := fun ⟨_, ⟨n, rfl⟩⟩ ↦ by simp [h₁.pow]
  surj x := by
    obtain ⟨n, y, hy⟩ := h₂ x
    use ⟨y, ⟨_, n, rfl⟩⟩, hy
  exists_of_eq {x y} hxy := by
    obtain ⟨n, hn⟩ := h₃ _ _ hxy
    use ⟨_, n, rfl⟩, hn

lemma mk_of_addCommGroup {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {f : M →ₗ[R] N} {r : R} (h₁ : IsUnit (algebraMap R (Module.End R N) r))
    (h₂ : ∀ (x : N), ∃ (n : ℕ) (y : M), r ^ n • x = f y)
    (h₃ : ∀ (x : M), f x = 0 → ∃ (n : ℕ), r ^ n • x = 0) :
    IsLocalizedModule.Away r f := by
  refine IsLocalizedModule.Away.mk h₁ h₂ fun x y hxy ↦ ?_
  have : f (x - y) = 0 := by simp [hxy]
  obtain ⟨n, hn⟩ := h₃ _ this
  use n
  simpa [smul_sub, sub_eq_zero] using! hn

variable (r) [IsLocalizedModule.Away r f]

variable (f) in
include f in
lemma isUnit_algebraMap : IsUnit (algebraMap R (Module.End R N) r) :=
  IsLocalizedModule.map_units (S := .powers r) f ⟨_, 1, by simp⟩

lemma exists_of_eq {x y : M} (h : f x = f y) : ∃ (n : ℕ), r ^ n • x = r ^ n • y := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := .powers r) h
  use n, hn

variable (f) in
lemma surj (y : N) : ∃ (n : ℕ) (x : M), r ^ n • y = f x := by
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalizedModule.surj (S := .powers r) f y
  use n, x, h

end IsLocalizedModule.Away

namespace ModuleCat
variable {R : Type*} [CommRing R]
end ModuleCat

namespace TopCat.Sheaf
open TopCat Opposite TopologicalSpace
universe u v w
variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} {ι : Type*} {B : ι → Opens X}

end TopCat.Sheaf

namespace TopologicalSpace.Opens
lemma IsBasis.exists_iSup_eq {X : Type u} [TopologicalSpace X] {ι : Type*}
    {U : ι → TopologicalSpace.Opens X} (hU : TopologicalSpace.Opens.IsBasis (Set.range U))
    (W : TopologicalSpace.Opens X) : ∃ (κ : Type u) (a : κ → ι), W = ⨆ (k : κ), U (a k) := by
  obtain ⟨Us, hsub, hUs⟩ := Opens.isBasis_iff_cover.mp hU W
  choose a ha using hsub
  use Us, fun i ↦ a i.2
  simp [hUs, ha, sSup_eq_iSup' Us]

lemma IsBasis.exists_iSup_eq_of_isCompact {X : Type u} [TopologicalSpace X] {ι : Type*}
    {U : ι → TopologicalSpace.Opens X} (hU : TopologicalSpace.Opens.IsBasis (Set.range U))
    (W : TopologicalSpace.Opens X) (hW : IsCompact W.1) :
    ∃ (κ : Type u) (_ : Finite κ) (a : κ → ι), W = ⨆ (k : κ), U (a k) := by
  obtain ⟨κ, a, heq⟩ := hU.exists_iSup_eq W
  obtain ⟨s, hs⟩ := hW.elim_finite_subcover _ (fun k : κ ↦ (U (a k)).2) (by simp [heq])
  use s, s.finite_toSet, a ∘ Subtype.val
  refine le_antisymm ?_ ?_
  · simpa [← SetLike.coe_subset_coe, Set.iUnion_subtype]
  · rw [heq, iSup_le_iff]
    intro i
    exact le_iSup_of_le _ le_rfl

end TopologicalSpace.Opens

namespace TopologicalSpace.IsOpenCover
variable {X ι : Type*} [TopologicalSpace X] {u : ι → Opens X}
lemma exists_finite_of_compactSpace (hu : IsOpenCover u) [CompactSpace X] :
    ∃ (s : Finset ι), IsOpenCover (fun i : s ↦ u i.1) := by
  rw [IsOpenCover, eq_top_iff, ← SetLike.coe_subset_coe] at hu
  obtain ⟨s, hs⟩ := IsCompact.elim_finite_subcover isCompact_univ _ (fun i ↦ (u i).2)
    (by simpa using! hu)
  use s
  simpa [IsOpenCover, eq_top_iff, ← SetLike.coe_subset_coe, Set.iUnion_subtype] using! hs

end TopologicalSpace.IsOpenCover
