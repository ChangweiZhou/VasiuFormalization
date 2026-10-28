import RequestProject.Vasiu.AffineBasisSheafTrivialization
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Finite free-sheaf sections are literal finite
products of coefficient sections, via native finite biproducts/evaluation. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM

/-- No affine hypothesis is necessary for this finite free-section comparison.
Evaluation preserves products and finite free sheaves are finite biproducts. -/
def finiteFreeSheafSectionsEquiv (X : Scheme.{u}) (U : X.Opens)
    (ι : Type u) [Fintype ι] :
    Γ((SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules),U)
      ≃ₗ[Γ(X,U)] (ι → Γ(X,U)) := by
  let F := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let family : ι → X.Modules := fun _ => SheafOfModules.unit X.ringCatSheaf
  letI : HasBiproduct family := HasBiproduct.of_hasProduct family
  let e : SheafOfModules.free (R := X.ringCatSheaf) ι ≅ ∏ᶜ family :=
    (biproduct.isoCoproduct family).symm ≪≫ biproduct.isoProduct family
  let E := F.mapIso e ≪≫ asIso (piComparison F family) ≪≫
    ModuleCat.piIsoPi (fun i => F.obj (family i))
  exact E.toLinearEquiv

/-- A supplied genuine free-sheaf trivialization produces the corresponding
actual section coordinate equivalence. -/
def trivializedSheafSectionsEquiv (X : Scheme.{u}) (U : X.Opens)
    (M : X.Modules) {ι : Type u} [Fintype ι]
    (J : M ≅ SheafOfModules.free (R := X.ringCatSheaf) ι) :
    Γ(M,U) ≃ₗ[Γ(X,U)] (ι → Γ(X,U)) := by
  let e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ((SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules),U) :=
    ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso J).toLinearEquiv
  exact e.trans (finiteFreeSheafSectionsEquiv X U ι)

end VasiuICM
#print axioms VasiuICM.finiteFreeSheafSectionsEquiv
#print axioms VasiuICM.trivializedSheafSectionsEquiv
