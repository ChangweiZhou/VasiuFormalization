/- Rebuilt from narrow durable donor source in ChangweiZhou/arithmetic-cohomology,
commit 03b36f2e8cb87677f89b0db236195dbfa1380832. Exact paths and Git blobs
are retained in the companion provenance JSON. Donor files have no separate
copyright header; no copyright attribution has been removed. -/
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Ring.ULift
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.Topology.Sheaves.Sheaf

/-! Actual small-Ext and injective-resolution foundations for abelian sheaves.
The coefficient-category instance is extracted unchanged from P1SheafCohomology;
the conclusions use the official Grothendieck-abelian category construction. -/

noncomputable section
universe u
open CategoryTheory TopologicalSpace

/-- The category of abelian groups `AddCommGrpCat.{u}` is a Grothendieck abelian category. This is
transported from `ModuleCat.{u} (ULift ℤ)`. It provides injective resolutions (and hence
`HasExt`) for abelian sheaves. -/
instance VasiuICM.addCommGrpCat_isGrothendieckAbelian :
    IsGrothendieckAbelian.{u} AddCommGrpCat.{u} :=
  IsGrothendieckAbelian.of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv (R := ℤ))).symm.trans
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence)

namespace VasiuICM

/-- Abelian sheaves on the actual open site have small Ext in the base universe. -/
theorem abelianSheaf_hasExt (X : TopCat.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) := by
  infer_instance

/-- The same original sheaf category has actual injective presentations. -/
theorem abelianSheaf_enoughInjectives (X : TopCat.{u}) :
    EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) := by
  infer_instance

end VasiuICM


#print axioms VasiuICM.addCommGrpCat_isGrothendieckAbelian
#print axioms VasiuICM.abelianSheaf_hasExt
#print axioms VasiuICM.abelianSheaf_enoughInjectives
