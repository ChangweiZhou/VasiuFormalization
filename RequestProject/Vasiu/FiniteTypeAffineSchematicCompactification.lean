import RequestProject.Vasiu.PolynomialChartSchematicClosure
import RequestProject.Vasiu.FiniteTypeAffinePolynomialClosedEmbedding

/-! A finite-type affine scheme over a noetherian ring has an actual
proper finitely presented schematic projective closure. The construction
uses its produced finite polynomial presentation, not a supplied embedding.
This ONE-affine-chart theorem does not assert a global compactification
of an arbitrary separated finite-type scheme. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (R B : Type u) [CommRing R] [IsNoetherianRing R] [CommRing B]
  [Algebra R B] [Algebra.FiniteType R B]

theorem finiteType_affine_exists_schematic_compactification :
    ∃ (Xbar : Scheme.{u}) (j : Spec (.of B) ⟶ Xbar) (p : Xbar ⟶ Spec (.of R)),
      IsOpenImmersion j ∧ IsProper p ∧ LocallyOfFinitePresentation p ∧
      j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  obtain ⟨ι,hι,φ,hφ,hclosed,hstructure⟩ :=
    finiteType_exists_polynomial_closedEmbedding R B
  letI : Fintype ι := hι
  let i := Spec.map (CommRingCat.ofHom φ.toRingHom)
  letI : IsClosedImmersion i := hclosed
  refine ⟨polynomialChartSchematicClosure i,polynomialChartToSchematicClosure i,
    polynomialChartSchematicClosureStructure i,inferInstance,inferInstance,inferInstance,?_⟩
  exact (polynomialChartToSchematicClosure_structure i).trans hstructure

end VasiuICM
#print axioms VasiuICM.finiteType_affine_exists_schematic_compactification
