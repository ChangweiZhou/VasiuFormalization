import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Formal unramifiedness descends along the actual faithfully flat scalar map,
by native Kähler base change and faithful tensor injection. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (R S B : Type*) [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Module.FaithfullyFlat R S]

theorem formallyUnramified_of_faithfullyFlat_tensor
    [Algebra.FormallyUnramified S (S ⊗[R] B)] : Algebra.FormallyUnramified R B := by
  letI : Algebra B (S ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  let e := KaehlerDifferential.tensorKaehlerEquivBase R S B (S ⊗[R] B)
  letI : Subsingleton (S ⊗[R] KaehlerDifferential R B) :=
    ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩
  constructor
  exact ⟨fun x y =>
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S)
      (KaehlerDifferential R B)) (Subsingleton.elim _ _)⟩

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.formallyUnramified_of_faithfullyFlat_tensor
