import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.AffineScheme

/-! The affine-chart O-algebra is the actual structural ring map obtained by
Spec's full faithfulness. Its module flatness follows from the original scheme
morphism and open chart, with no Noetherian coordinate-ring assumption. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
variable {O : Type} [CommRing O] {Y : Scheme.{0}}
variable (fY : Y ⟶ Spec (CommRingCat.of O))
variable (A : CommRingCat) (j : Spec A ⟶ Y)

def affineChartGroundHom : O →+* A := (Spec.preimage (j ≫ fY)).hom

theorem affineChartGroundHom_spec :
    Spec.map (CommRingCat.ofHom (affineChartGroundHom fY A j)) = j ≫ fY :=
  Spec.map_preimage (j ≫ fY)

theorem affineChartGroundHom_flat [Flat fY] [IsOpenImmersion j] :
    (affineChartGroundHom fY A j).Flat := by
  have hflat : Flat (Spec.map (CommRingCat.ofHom (affineChartGroundHom fY A j))) := by
    rw [affineChartGroundHom_spec]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mp hflat

theorem affineChartGroundAlgebra_flat [Flat fY] [IsOpenImmersion j] :
    letI := (affineChartGroundHom fY A j).toAlgebra
    Module.Flat O A := by
  letI := (affineChartGroundHom fY A j).toAlgebra
  exact affineChartGroundHom_flat fY A j

end VasiuICM
#print axioms VasiuICM.affineChartGroundHom_spec
#print axioms VasiuICM.affineChartGroundHom_flat
#print axioms VasiuICM.affineChartGroundAlgebra_flat
