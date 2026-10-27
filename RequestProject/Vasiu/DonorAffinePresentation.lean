/- Exact narrow donor adaptation from ChangweiZhou/arithmetic-cohomology
commit 03b36f2e8cb87677f89b0db236195dbfa1380832, RequestProject/ClosedImmersion/AffinePresentation.lean.
Git blob e27e5ac3c587b0b531d24a1dd0d11faf211bde5c; original SHA256 9d1a996ebc6609e9bed8926ae6a45bf7b22875ccc2d13f6ca731fe3a35b54f80.
Original comments and notices retained. Adaptations: module/public wrappers removed;
imports remapped within this bounded affine-localization closure; all source
heartbeat overrides removed. AffineDenominators additionally replaces Away.surj
with native IsLocalizedModule.surj and its powers witness. No all-degree
cohomology or base-change conclusion is imported. -/
/-
Copyright (c) 2026. Released under the Apache 2.0 license.
The affine presentation argument is adapted from Mathlib commit
27726143a646b39b10712b9078ce7506744777b4, Modules/Tilde.lean.
-/
import RequestProject.Vasiu.DonorFinitePresentation
/-! Globally presented affine module sheaves and their actual section modules. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite

namespace ArithCoh.ClosedImmersion

variable {R : CommRingCat.{u}}

local instance : HasWeakSheafify (_root_.Opens.grothendieckTopology (Spec R))
    AddCommGrpCat.{u} := HasSheafify.isRightAdjoint

local instance : HasFiniteLimits (SheafOfModules.{u} (Spec R).ringCatSheaf) :=
  inferInstanceAs (HasFiniteLimits ((Spec R).Modules))

/-- A globally presented module sheaf on `Spec R` is its actual affine tilde module.
This uses cokernels and full faithfulness, with no hypothesis on section finiteness. -/
theorem isIso_fromTildeΓ_of_presentation (M : (Spec R).Modules)
    (P : SheafOfModules.Presentation.{u} M) : IsIso M.fromTildeΓ := by
  rw [isIso_fromTildeΓ_iff]
  let g := (tilde.functor R).preimage <| (tildeFinsupp _).hom ≫
    P.relations.π ≫ kernel.ι _ ≫ (tildeFinsupp _).inv
  let iso : cokernel ((tilde.functor R).map g) ≅
      cokernel (P.relations.π ≫ kernel.ι _) := by
    refine cokernel.mapIso _ _ (tildeFinsupp _) (tildeFinsupp _) ?_
    simp only [g, (tilde.functor R).map_preimage]
    simp
  exact ⟨cokernel g, ⟨PreservesCokernel.iso (tilde.functor R) g ≪≫ iso ≪≫
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) P.isColimit⟩⟩

/-- A finite global set of sheaf generators on an affine scheme gives a finite
module of actual global sections. The presentation-to-tilde theorem supplies the
necessary affine comparison before full faithfulness reflects the epimorphism. -/
theorem finite_sections_of_presentation (M : (Spec R).Modules)
    (P : SheafOfModules.Presentation.{u} M) [P.generators.IsFiniteType] :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  haveI : IsIso M.fromTildeΓ := isIso_fromTildeΓ_of_presentation M P
  haveI : Epi P.generators.π := P.generators.epi
  let f : ModuleCat.of R (P.generators.I →₀ R) ⟶ (moduleSpecΓFunctor (R := R)).obj M :=
    (tilde.functor R).preimage ((tildeFinsupp P.generators.I).hom ≫
      P.generators.π ≫ inv M.fromTildeΓ)
  haveI : Epi ((tilde.functor R).map f) := by
    have hf : (tilde.functor R).map f =
        (tildeFinsupp P.generators.I).hom ≫ P.generators.π ≫ inv M.fromTildeΓ :=
      (tilde.functor R).map_preimage _
    rw [hf]
    infer_instance
  haveI : Epi f := (tilde.functor R).epi_of_epi_map inferInstance
  exact Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp inferInstance)

/-- Over a Noetherian ring, finite global sheaf generators give finite presentation
of the actual affine section module. -/
theorem finitePresentation_sections_of_presentation (M : (Spec R).Modules)
    [IsNoetherianRing R] (P : SheafOfModules.Presentation.{u} M)
    [P.generators.IsFiniteType] :
    Module.FinitePresentation R ((moduleSpecΓFunctor (R := R)).obj M) := by
  haveI := finite_sections_of_presentation M P
  exact Module.finitePresentation_of_finite R _

end ArithCoh.ClosedImmersion

