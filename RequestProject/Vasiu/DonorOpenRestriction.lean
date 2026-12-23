/- Exact narrow donor adaptation from ChangweiZhou/arithmetic-cohomology
commit 03b36f2e8cb87677f89b0db236195dbfa1380832, RequestProject/ClosedImmersion/OpenRestriction.lean.
Git blob 9ab537377c17cf834a372bfba5842d01c92e64bc; original SHA256 68ad18be2a1d1511062ca6bb041fbba6f07e9ce002613784e4ed47947a82ff8f.
Original comments and notices retained. Adaptations: module/public wrappers removed;
imports remapped within this bounded affine-localization closure; all source
heartbeat overrides removed. AffineDenominators additionally replaces Away.surj
with native IsLocalizedModule.surj and its powers witness. No all-degree
cohomology or base-change conclusion is imported. -/
/-
Copyright (c) 2025 Joël Riou; 2026 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Andrew Yang

Scoped backport of Mathlib's Topology/Sheaves/{Over,Module}.lean and
AlgebraicGeometry/Modules/Sheaf.lean, adapted to the project's pinned Lean4.28 API.
No scheme, projective space, twist, or cohomology definition is replaced.
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Topology.Sheaves.Over
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
noncomputable section
universe u v w
open CategoryTheory Topology

namespace TopologicalSpace.Opens
variable {X : Type u} [TopologicalSpace X] (U : Opens X) {A : Type*} [Category* A]

/-- Membership in the topological Grothendieck topology, unfolded. -/
theorem mem_grothendieckTopology (W : Opens X) (S : Sieve W) :
    S ∈ Opens.grothendieckTopology X W ↔
      ∀ x ∈ W, ∃ (V : Opens X) (f : V ⟶ W), S f ∧ x ∈ V := Iff.rfl

/-- Topological open covers are exactly covers of the terminal site object. -/
theorem coversTop_iff {ι : Type*} (V : ι → Opens X) :
    (Opens.grothendieckTopology X).CoversTop V ↔ IsOpenCover V := by
  constructor
  · intro h
    apply top_unique
    intro x hx
    have cov := h ⊤
    rw [Opens.mem_grothendieckTopology] at cov
    obtain ⟨W, f, ⟨j, ⟨g⟩⟩, hxW⟩ := cov x hx
    exact Opens.mem_iSup.mpr ⟨j, g.le hxW⟩
  · intro h W
    rw [Opens.mem_grothendieckTopology]
    intro x hxW
    have hx : x ∈ iSup V := by rw [h]; trivial
    obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp hx
    exact ⟨W ⊓ V j, homOfLE inf_le_left,
      ⟨j, ⟨homOfLE inf_le_right⟩⟩, ⟨hxW, hxj⟩⟩

section grothendieckTopology

instance : U.overEquivalence.functor.IsDenseSubsite
    ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology U) where
  functorPushforward_mem_iff {V S} := by
    simp only [Opens.mem_grothendieckTopology, Sieve.mem_functorPushforward_functor]
    constructor
    · intro H x hxV
      obtain ⟨W, f, hW, hxW⟩ := H ⟨x, V.hom.le hxV⟩ hxV
      exact ⟨_, ((U.overEquivalence.symm.toAdjunction.homEquiv _ _ ).symm f).left,
        ⟨_, _, 𝟙 _, hW, rfl⟩, _, hxW, rfl⟩
    · intro H x hxV
      obtain ⟨W, f, ⟨W', hW'V, hWW', hSW'V, rfl⟩, hxW⟩ := H x hxV
      exact ⟨_, U.overEquivalence.functor.map hW'V,
        S.downward_closed hSW'V (U.overEquivalence.unitInv.app W'), hWW'.le hxW⟩

instance : U.overEquivalence.symm.inverse.IsDenseSubsite
      ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology U) :=
  inferInstanceAs (U.overEquivalence.functor.IsDenseSubsite ..)

instance : U.overEquivalence.inverse.IsDenseSubsite
      (Opens.grothendieckTopology U) ((Opens.grothendieckTopology X).over U) :=
  inferInstanceAs (U.overEquivalence.symm.functor.IsDenseSubsite ..)

instance {X : TopCat} (U : Opens X)
    [((Opens.grothendieckTopology X).overPullback A U).IsRightAdjoint] :
    (U.sheafRestrict (C := A)).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso U.overPullbackSheafEquivOver

end grothendieckTopology


end TopologicalSpace.Opens

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} (U : Opens X) (R : X.Sheaf RingCat.{v})

end TopologicalSpace.Opens

namespace SheafOfModules
variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
end SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules
open SheafOfModules TopologicalSpace
variable {X Y : Scheme.{u}}
end AlgebraicGeometry.Scheme.Modules
