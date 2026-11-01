import RequestProject.Reuse.FaithfulFlatKaehlerProjectiveDescent
import RequestProject.Reuse.FaithfulFlatCotangentBaseChange

/-! Genuine tensor-base-change smoothness descent. No terminal kernel equality,
comparison, or presentation-ring smoothness certificate is supplied. Smoothness
of the actual tensor base change is the explicit input being descended. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
universe u
variable (D S B : Type u) [CommRing D] [CommRing S] [CommRing B]
  [Algebra D S] [Algebra D B]
  [Module.FaithfullyFlat D S] [Algebra.FinitePresentation D B]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem formallySmooth_of_faithful_tensorBaseChange
    [Algebra.FormallySmooth S (S ⊗[D] B)] : Algebra.FormallySmooth D B where
  projective_kaehlerDifferential :=
    kaehler_projective_of_faithful_pushout D S B (S ⊗[D] B)
  subsingleton_h1Cotangent :=
    FaithfulFlatSmoothDescent.h1Cotangent_subsingleton_of_baseChange (D := D) (B := B) S

theorem smooth_of_faithful_tensorBaseChange
    [Algebra.Smooth S (S ⊗[D] B)] : Algebra.Smooth D B where
  formallySmooth := formallySmooth_of_faithful_tensorBaseChange D S B
  finitePresentation := inferInstance

end VasiuICM
#print axioms VasiuICM.formallySmooth_of_faithful_tensorBaseChange
#print axioms VasiuICM.smooth_of_faithful_tensorBaseChange
