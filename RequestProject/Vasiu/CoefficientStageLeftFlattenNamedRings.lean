import RequestProject.Vasiu.CoefficientStageLeftFlattenEquiv

noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R0 R : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]

def coefficientStageLeftNestedRing (E : Subalgebra R0 R) (T : Subalgebra E R)
    (B : Type u) [CommRing B] [Algebra R0 B] : Type u := T ⊗[E] (E ⊗[R0] B)
instance (E : Subalgebra R0 R) (T : Subalgebra E R)
    (B : Type u) [CommRing B] [Algebra R0 B] :
    CommRing (coefficientStageLeftNestedRing E T B) := inferInstanceAs (CommRing (T ⊗[E] (E ⊗[R0] B)))
instance (E : Subalgebra R0 R) (T : Subalgebra E R)
    (B : Type u) [CommRing B] [Algebra R0 B] :
    Algebra T (coefficientStageLeftNestedRing E T B) := inferInstanceAs (Algebra T (T ⊗[E] (E ⊗[R0] B)))

def coefficientStageFlatRing (E : Subalgebra R0 R) (T : Subalgebra E R)
    (B : Type u) [CommRing B] [Algebra R0 B] : Type u := T ⊗[R0] B
instance (E : Subalgebra R0 R) (T : Subalgebra E R)
    (B : Type u) [CommRing B] [Algebra R0 B] :
    CommRing (coefficientStageFlatRing E T B) := inferInstanceAs (CommRing (T ⊗[R0] B))
instance (E : Subalgebra R0 R) (T : Subalgebra E R)
    (B : Type u) [CommRing B] [Algebra R0 B] :
    Algebra T (coefficientStageFlatRing E T B) := inferInstanceAs (Algebra T (T ⊗[R0] B))

variable (E : Subalgebra R0 R) (T : Subalgebra E R)
  {B C : Type u} [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]

def coefficientStageLeftNamedMap (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) :
    coefficientStageLeftNestedRing E T B →ₐ[T] coefficientStageLeftNestedRing E T C :=
  Algebra.TensorProduct.map (AlgHom.id T T) f

def coefficientStageFlatNamedMap (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) :
    coefficientStageFlatRing E T B →ₐ[T] coefficientStageFlatRing E T C :=
  coefficientStageLeftFlattenMap E T f

def coefficientStageLeftNamedFlattenEquiv (B : Type u) [CommRing B] [Algebra R0 B] :
    coefficientStageLeftNestedRing E T B ≃ₐ[T] coefficientStageFlatRing E T B :=
  coefficientStageLeftFlattenEquiv E T B

theorem coefficientStageLeftNamedFlatten_naturality
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) (x : coefficientStageLeftNestedRing E T B) :
    coefficientStageLeftNamedFlattenEquiv E T C (coefficientStageLeftNamedMap E T f x) =
      coefficientStageFlatNamedMap E T f (coefficientStageLeftNamedFlattenEquiv E T B x) :=
  coefficientStageLeftFlattenEquiv_naturality E T f x

end VasiuICM
#print axioms VasiuICM.coefficientStageLeftNamedFlatten_naturality
