/- Exact narrow donor adaptation from ChangweiZhou/arithmetic-cohomology
commit 03b36f2e8cb87677f89b0db236195dbfa1380832, RequestProject/ClosedImmersion/AffineLocalizing.lean.
Git blob a2c3f8faffd90c2dbc0eed78eebf067250d47d77; original SHA256 be3d253753308c8252b874a3a2f65fe666b3e139c96c6eb786223b993cec9efb.
Original comments and notices retained. Adaptations: module/public wrappers removed;
imports remapped within this bounded affine-localization closure; all source
heartbeat overrides removed. AffineDenominators additionally replaces Away.surj
with native IsLocalizedModule.surj and its powers witness. No all-degree
cohomology or base-change conclusion is imported. -/
/-
Copyright (c) 2026. Released under the Apache 2.0 license.
Scoped backport from Mathlib commit 27726143a646b39b10712b9078ce7506744777b4.
Original authors: Andrew Yang, Joël Riou, Christian Merten.
-/

import RequestProject.Vasiu.DonorAffineLocalization
import Mathlib.AlgebraicGeometry.Restrict

/-! Actual affine module sheaves whose restrictions are module localizations. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace PrimeSpectrum

namespace SheafOfModules
section
variable {C : Type u} [Category.{u} C] {D : Type u} [Category.{u} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous.{u} F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

end
end SheafOfModules

namespace AlgebraicGeometry
variable {R : CommRingCat.{u}}
instance : (modulesSpecToSheaf (R := R)).Faithful := SpecModulesToSheafFullyFaithful.faithful

instance : (modulesSpecToSheaf (R := R)).Full := SpecModulesToSheafFullyFaithful.full

namespace Scheme.Modules
variable {M : (Spec R).Modules} {U V : (Spec R).Opens}

instance : Module R Γ(M, U) :=
  inferInstanceAs <| Module R ((modulesSpecToSheaf.obj M).obj.obj (.op U))

instance : IsScalarTower R Γ(Spec R, U) Γ(M, U) :=
  IsScalarTower.of_compHom R Γ(Spec R, U) Γ(M, U)

end Scheme.Modules

namespace Scheme.Modules
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

end Scheme.Modules

section IsLocalizing

variable (M : (Spec R).Modules) (f : R) {S : CommRingCat.{u}} (φ : R ⟶ S)

open TopologicalSpace

/- TODO: Once `IsIso M.fromTildeΓ` is shown to be equivalent to `M` being quasicoherent, use
this to show that quasicoherent sheaves pushforward to quasicoherent sheaves for affine morphisms -/

end IsLocalizing

end AlgebraicGeometry
