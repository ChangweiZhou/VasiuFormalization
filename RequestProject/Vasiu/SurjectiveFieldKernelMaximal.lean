import Mathlib.RingTheory.Ideal.Maps

set_option backward.isDefEq.respectTransparency false

noncomputable section
universe u
namespace VasiuICM

theorem surjectiveFieldKernel_isMaximal
    {A K : Type u} [CommRing A] [Field K] (f : A →+* K) (hf : Function.Surjective f) :
    (RingHom.ker f).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective f hf

end VasiuICM
#print axioms VasiuICM.surjectiveFieldKernel_isMaximal
