import RequestProject.Vasiu.TensorLiftOfCoefficientSurjective
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Surjectivity of two algebra generators persists under scalar extension. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {K S B C V : Type u} [CommRing K] [CommRing S] [CommRing B]
  [CommRing C] [CommRing V] [Algebra K S] [Algebra K B] [Algebra K C] [Algebra K V]

theorem tensorLift_surjective_baseChange
    (l : B →ₐ[K] V) (r : C →ₐ[K] V)
    (h : Function.Surjective (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _))) :
    Function.Surjective (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.map (AlgHom.id S S) l)
      (Algebra.TensorProduct.map (AlgHom.id S S) r) (fun _ _ => Commute.all _ _)) := by
  apply tensorLift_of_leftCoefficient_surjective l r
  exact Algebra.TensorProduct.map_surjective (AlgHom.id S S)
    (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _))
    (fun s => ⟨s,rfl⟩) h

end VasiuICM
#print axioms VasiuICM.tensorLift_surjective_baseChange
