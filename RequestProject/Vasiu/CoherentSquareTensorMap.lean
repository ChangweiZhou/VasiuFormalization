import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.TensorProduct.Maps

/-! The canonical tensor-to-triple map of a coherent algebra square. It is
constructed from the SAME four maps and exact square, not chosen as an
abstract comparison. Its domain is finitely presented over the coefficient
ring under the actual finite-presentation hypotheses. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R A B C T : Type u}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]

/-- The unique canonical tensor map attached to a coherent restriction square. -/
def coherentSquareTensorMap (f : A →ₐ[R] B) (g : A →ₐ[R] C)
    (l : B →ₐ[R] T) (r : C →ₐ[R] T) (h : l.comp f = r.comp g) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    B ⊗[A] C →ₐ[R] T := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  letI := (l.comp f).toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom (l.comp f)
  let lA : B →ₐ[A] T := { l.toRingHom with commutes' := fun a => rfl }
  let rA : C →ₐ[A] T :=
    { r.toRingHom with commutes' := fun a => (AlgHom.congr_fun h a).symm }
  exact (Algebra.TensorProduct.lift lA rA (fun _ _ => Commute.all _ _)).restrictScalars R

theorem coherentSquareTensorMap_tmul (f : A →ₐ[R] B) (g : A →ₐ[R] C)
    (l : B →ₐ[R] T) (r : C →ₐ[R] T) (h : l.comp f = r.comp g)
    (b : B) (c : C) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    coherentSquareTensorMap f g l r h (b ⊗ₜ[A] c) = l b * r c := rfl

/-- The tensor domain needed by eventual SAME-map bijectivity really is
finitely presented; finite indexing or flatness alone is not substituted. -/
theorem coherentSquareTensorDomain_finitePresentation
    [Algebra.FinitePresentation R A] [Algebra.FinitePresentation R B]
    [Algebra.FinitePresentation R C] (f : A →ₐ[R] B) (g : A →ₐ[R] C) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    Algebra.FinitePresentation R (B ⊗[A] C) := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  letI : Algebra.FinitePresentation A C :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R A C
  letI : Algebra.FinitePresentation B (B ⊗[A] C) := inferInstance
  exact Algebra.FinitePresentation.trans R B (B ⊗[A] C)

end VasiuICM
#print axioms VasiuICM.coherentSquareTensorMap
#print axioms VasiuICM.coherentSquareTensorDomain_finitePresentation
