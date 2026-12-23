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

variable (r) [IsLocalizedModule.Away r f]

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
end TopologicalSpace.Opens

namespace TopologicalSpace.IsOpenCover
variable {X ι : Type*} [TopologicalSpace X] {u : ι → Opens X}
end TopologicalSpace.IsOpenCover
