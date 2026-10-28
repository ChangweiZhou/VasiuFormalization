import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-! Smoothness of the same coefficient model persists on enlargement of a
coefficient subalgebra, using the native tensor comparison. -/
noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM
variable {C : Type u} {R : Type v} {B : Type w}
  [CommRing C] [CommRing R] [Algebra C R]
  [CommRing B] [Algebra C B]

theorem smooth_coefficient_stage_mono
    {F G : Subalgebra C R} (hFG : F ≤ G)
    [Algebra.Smooth F (F ⊗[C] B)] :
    Algebra.Smooth G (G ⊗[C] B) := by
  letI : Algebra F G := (Subalgebra.inclusion hFG).toAlgebra
  letI : IsScalarTower C F G := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.Smooth.of_equiv (R := G) (A := G ⊗[F] (F ⊗[C] B))
    (B := G ⊗[C] B) (Algebra.TensorProduct.cancelBaseChange C F G G B)

end VasiuICM
#print axioms VasiuICM.smooth_coefficient_stage_mono
