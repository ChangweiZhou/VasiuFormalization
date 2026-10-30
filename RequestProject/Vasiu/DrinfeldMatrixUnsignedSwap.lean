import RequestProject.Vasiu.DrinfeldMatrixSectionArithmetic
import RequestProject.Vasiu.IntrinsicThreeBasisSwap

/-! Unsigned exchange of BOTH matrix indices and the actual ordered section
columns. This is the P↔Q operation, not the signed symplectic matrix. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM

def unsignedSwapConjugateMatrix {A : Type*} (C : Matrix (Fin 2) (Fin 2) A) :
    Matrix (Fin 2) (Fin 2) A := fun i j => C i.rev j.rev

namespace CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n : ℕ} [NeZero n]
  (P Q : SchemeHomOver t G.hom) (C : Matrix (Fin 2) (Fin 2) (ZMod n))

theorem matrixFirst_unsignedSwap :
    G.matrixFirstSection t Q P (unsignedSwapConjugateMatrix C) =
      G.matrixSecondSection t P Q C := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t Q P (C 1 1).val (C 0 1).val =
    G.toAnthropicRelativeGroupLaw.linCombOver t P Q (C 0 1).val (C 1 1).val
  exact G.linCombOver_swap t P Q _ _

theorem matrixSecond_unsignedSwap :
    G.matrixSecondSection t Q P (unsignedSwapConjugateMatrix C) =
      G.matrixFirstSection t P Q C := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t Q P (C 1 0).val (C 0 0).val =
    G.toAnthropicRelativeGroupLaw.linCombOver t P Q (C 0 0).val (C 1 0).val
  exact G.linCombOver_swap t P Q _ _

end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirst_unsignedSwap
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecond_unsignedSwap
