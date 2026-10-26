/- Durable narrow H1-only donor extraction from ChangweiZhou/arithmetic-cohomology
commit 03b36f2e8cb87677f89b0db236195dbfa1380832; RequestProject/Curves/ModuleAbSheaf.lean
Git blob 4b3b9955168c4ec840b183ca345ec49c75f438aa. Original source has no separate copyright header.
Adaptations: legacy module/public syntax removed; six imports redirected locally.
Proof bodies retained. -/
import Mathlib.AlgebraicGeometry.Modules.Sheaf


noncomputable section
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.Curves
variable {X : Scheme.{u}}

/-- The abelian sheaf underlying an `𝒪_X`-module. -/
abbrev modAb (L : X.Modules) : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj L

end ArithCoh.Curves

