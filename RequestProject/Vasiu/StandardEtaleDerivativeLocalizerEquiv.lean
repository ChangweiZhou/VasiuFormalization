import Mathlib.RingTheory.Etale.StandardEtale

/-! Adding the already invertible derivative to a standard-étale localizer
changes neither the actual algebra nor its distinguished generator. -/
noncomputable section
open Polynomial
namespace VasiuICM.EtaleDeformation
variable {R : Type*} [CommRing R]

def derivativeLocalizerEquiv (P Q : StandardEtalePair R)
    (hf : Q.f = P.f) (hg : Q.g = P.g * P.f.derivative) :
    Q.Ring ≃ₐ[R] P.Ring := by
  have hQP : Q.HasMap P.X := by
    constructor
    · rw [hf]
      exact P.hasMap_X.1
    · rw [hg,map_mul]
      exact P.hasMap_X.2.mul P.hasMap_X.isUnit_derivative_f
  have hPQ : P.HasMap Q.X := by
    constructor
    · rw [← hf]
      exact Q.hasMap_X.1
    · have hu := Q.hasMap_X.2
      rw [hg,map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu
  exact AlgEquiv.ofAlgHom (Q.lift P.X hQP) (P.lift Q.X hPQ)
    (by apply P.hom_ext; simp)
    (by apply Q.hom_ext; simp)

@[simp] theorem derivativeLocalizerEquiv_X (P Q : StandardEtalePair R)
    (hf : Q.f = P.f) (hg : Q.g = P.g * P.f.derivative) :
    derivativeLocalizerEquiv P Q hf hg Q.X = P.X := by
  simp [derivativeLocalizerEquiv]

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.derivativeLocalizerEquiv
#print axioms VasiuICM.EtaleDeformation.derivativeLocalizerEquiv_X
