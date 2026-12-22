import RequestProject.Vasiu.AffineGroupInnerHom
import RequestProject.Vasiu.DeligneUniversalMatrixShape

noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open AffineGroupHopf GeneralLinearCoordinate ModularCurveShimura

/-- Conjugation of the actual Deligne inclusion into the direct real GL2. -/
def directDeligneConjugate (g : RealGL2) :
    AffineGroupHopf.Hom DeligneTorus.affineGroup DeligneTorus.ambientGroup :=
  Hom.comp (innerHom DeligneTorus.ambientGroup
    ((affineGroupPointsMulEquiv (Fin 2) ℝ).symm g)) DeligneTorus.inclusion

private theorem realMatrix_mapAlg {A : Type} [CommRing A] [Algebra ℝ A]
    (g : DeligneTorus.ambientGroup.Points ℝ) :
    affineGroupPointsMulEquiv (Fin 2) ℝ
      (Points.mapAlg DeligneTorus.ambientGroup (Algebra.ofId ℝ A) g) =
      Matrix.GeneralLinearGroup.map (algebraMap ℝ A)
        (affineGroupPointsMulEquiv (Fin 2) ℝ g) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

/-- Equality is tested on the universal Deligne point, so this is equality
of actual Hopf morphisms, not an appeal to real-point faithfulness. -/
theorem directDeligneConjugate_eq_of_complexStructure (g k : RealGL2)
    (he : g * hImaginaryMatrix * g⁻¹ = k * hImaginaryMatrix * k⁻¹) :
    directDeligneConjugate g = directDeligneConjugate k := by
  let x : DeligneTorus.affineGroup.Points DeligneTorus.affineGroup.Coord := Points.ofAlgHom (AlgHom.id ℝ DeligneTorus.affineGroup.Coord)
  have hx : Hom.pointsMap (directDeligneConjugate g) x =
      Hom.pointsMap (directDeligneConjugate k) x := by
    apply (affineGroupPointsMulEquiv (Fin 2) ℝ).injective
    rw [directDeligneConjugate, directDeligneConjugate, Hom.pointsMap_comp,
      Hom.pointsMap_comp, innerHom_pointsMap, innerHom_pointsMap]
    simp only [map_mul, map_inv, realMatrix_mapAlg, MulEquiv.apply_symm_apply]
    change Matrix.GeneralLinearGroup.map (algebraMap ℝ DeligneTorus.affineGroup.Coord) g * delignePointMatrix x *
      (Matrix.GeneralLinearGroup.map (algebraMap ℝ DeligneTorus.affineGroup.Coord) g)⁻¹ =
      Matrix.GeneralLinearGroup.map (algebraMap ℝ DeligneTorus.affineGroup.Coord) k * delignePointMatrix x *
        (Matrix.GeneralLinearGroup.map (algebraMap ℝ DeligneTorus.affineGroup.Coord) k)⁻¹
    apply delignePointMatrix_conjugate_eq
    have hm := congrArg (Matrix.GeneralLinearGroup.map (algebraMap ℝ DeligneTorus.affineGroup.Coord)) he
    simp only [map_mul, map_inv] at hm
    exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) DeligneTorus.affineGroup.Coord =>
      (M : Matrix (Fin 2) (Fin 2) DeligneTorus.affineGroup.Coord)) hm
  apply BialgHom.ext
  intro a
  exact congrArg (fun z : DeligneTorus.ambientGroup.Points DeligneTorus.affineGroup.Coord => z a) hx

#print axioms directDeligneConjugate_eq_of_complexStructure
end VasiuICM
