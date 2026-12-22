import Mathlib.Data.Real.Basic
import RequestProject.Concrete.AffineGroupPoints

/-!
# Represented conjugation of a real affine-group morphism

Conjugation is built as an actual coordinate algebra map using the existing
point convolution. Its counit and comultiplication laws are proved using the
identity point and the two universal tensor-product points. Thus the result
is an actual represented group morphism, not a supplied natural-point action.
This is the narrow represented ingredient for the fixed modular Hodge orbit.
-/

noncomputable section
namespace VasiuICM.AffineGroupHopf.Hom

open scoped TensorProduct

variable {S T : AffineGroupHopf.{0, 0} ℝ}

private theorem tensor_pair_point_product (G : AffineGroupHopf.{0, 0} ℝ)
    {A : Type*} [CommRing A] [Algebra ℝ A] (f : G.Coord →ₐ[ℝ] A) :
    Points.toAlgHom
      ((Points.ofAlgHom ((Algebra.TensorProduct.includeLeft : A →ₐ[ℝ] A ⊗[ℝ] A).comp f) :
          G.Points (A ⊗[ℝ] A)) *
        Points.ofAlgHom ((Algebra.TensorProduct.includeRight : A →ₐ[ℝ] A ⊗[ℝ] A).comp f)) =
      (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom ℝ G.Coord) := by
  change (Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : A →ₐ[ℝ] A ⊗[ℝ] A).comp f)
    ((Algebra.TensorProduct.includeRight : A →ₐ[ℝ] A ⊗[ℝ] A).comp f)
    (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom ℝ G.Coord) = _
  congr 1
  apply Algebra.TensorProduct.ext'
  intro x y
  simp

private theorem universal_point_product (G : AffineGroupHopf.{0, 0} ℝ) :
    Points.toAlgHom
      ((Points.ofAlgHom (Algebra.TensorProduct.includeLeft :
          G.Coord →ₐ[ℝ] G.Coord ⊗[ℝ] G.Coord) : G.Points (G.Coord ⊗[ℝ] G.Coord)) *
        Points.ofAlgHom (Algebra.TensorProduct.includeRight :
          G.Coord →ₐ[ℝ] G.Coord ⊗[ℝ] G.Coord)) =
      Bialgebra.comulAlgHom ℝ G.Coord := by
  simpa only [AlgHom.comp_id, Algebra.TensorProduct.map_id, AlgHom.id_comp] using!
    tensor_pair_point_product G (AlgHom.id ℝ G.Coord)

/-- The actual pullback on coordinate rings of conjugation by a real target point. -/
def realConjugateCoord (t : T.Points ℝ) (f : AffineGroupHopf.Hom S T) :
    T.Coord →ₐ[ℝ] S.Coord :=
  Points.toAlgHom
    (Points.mapAlg T (Algebra.ofId ℝ S.Coord) t *
      Points.ofAlgHom (f : T.Coord →ₐ[ℝ] S.Coord) *
      (Points.mapAlg T (Algebra.ofId ℝ S.Coord) t)⁻¹)

private theorem real_constant_point_map (t : T.Points ℝ)
    {A : Type*} [CommRing A] [Algebra ℝ A] (a : S.Coord →ₐ[ℝ] A) :
    Points.mapAlg T a (Points.mapAlg T (Algebra.ofId ℝ S.Coord) t) =
      Points.mapAlg T (Algebra.ofId ℝ A) t := by
  apply Points.ext
  intro x
  change a (algebraMap ℝ S.Coord (t x)) = algebraMap ℝ A (t x)
  exact a.commutes (t x)

/-- Evaluation on every real algebra gives actual pointwise conjugation. -/
theorem realConjugateCoord_points (t : T.Points ℝ) (f : AffineGroupHopf.Hom S T)
    {A : Type*} [CommRing A] [Algebra ℝ A] (s : S.Points A) :
    (Points.ofAlgHom ((Points.toAlgHom s).comp (realConjugateCoord t f)) : T.Points A) =
      Points.mapAlg T (Algebra.ofId ℝ A) t * pointsMap f s *
        (Points.mapAlg T (Algebra.ofId ℝ A) t)⁻¹ := by
  change Points.mapAlg T (Points.toAlgHom s)
    (Points.mapAlg T (Algebra.ofId ℝ S.Coord) t *
      Points.ofAlgHom (f : T.Coord →ₐ[ℝ] S.Coord) *
      (Points.mapAlg T (Algebra.ofId ℝ S.Coord) t)⁻¹) = _
  rw [map_mul, map_mul, map_inv, real_constant_point_map]
  rfl

private theorem realConjugateCoord_counit (t : T.Points ℝ)
    (f : AffineGroupHopf.Hom S T) :
    (Bialgebra.counitAlgHom ℝ S.Coord).comp (realConjugateCoord t f) =
      Bialgebra.counitAlgHom ℝ T.Coord := by
  have h := realConjugateCoord_points t f (1 : S.Points ℝ)
  simp only [map_one, mul_one, mul_inv_cancel] at h
  apply AlgHom.ext
  intro x
  have hx := congrArg (fun p : T.Points ℝ => p x) h
  simpa using! hx

private theorem realConjugateCoord_comul (t : T.Points ℝ)
    (f : AffineGroupHopf.Hom S T) :
    (Algebra.TensorProduct.map (realConjugateCoord t f) (realConjugateCoord t f)).comp
        (Bialgebra.comulAlgHom ℝ T.Coord) =
      (Bialgebra.comulAlgHom ℝ S.Coord).comp (realConjugateCoord t f) := by
  let s₁ : S.Points (S.Coord ⊗[ℝ] S.Coord) := Points.ofAlgHom Algebra.TensorProduct.includeLeft
  let s₂ : S.Points (S.Coord ⊗[ℝ] S.Coord) := Points.ofAlgHom Algebra.TensorProduct.includeRight
  have hmul :
      (Points.ofAlgHom ((Points.toAlgHom (s₁ * s₂)).comp (realConjugateCoord t f)) :
        T.Points (S.Coord ⊗[ℝ] S.Coord)) =
      Points.ofAlgHom ((Points.toAlgHom s₁).comp (realConjugateCoord t f)) *
        Points.ofAlgHom ((Points.toAlgHom s₂).comp (realConjugateCoord t f)) := by
    rw [realConjugateCoord_points, realConjugateCoord_points,
      realConjugateCoord_points, map_mul]
    simp only [mul_assoc, inv_mul_cancel_left]
  have h := congrArg Points.toAlgHom hmul
  change (Points.toAlgHom (s₁ * s₂)).comp (realConjugateCoord t f) =
    Points.toAlgHom
      ((Points.ofAlgHom ((Algebra.TensorProduct.includeLeft : S.Coord →ₐ[ℝ] (S.Coord ⊗[ℝ] S.Coord)).comp
          (realConjugateCoord t f)) : T.Points (S.Coord ⊗[ℝ] S.Coord)) *
        Points.ofAlgHom ((Algebra.TensorProduct.includeRight : S.Coord →ₐ[ℝ] (S.Coord ⊗[ℝ] S.Coord)).comp
          (realConjugateCoord t f))) at h
  dsimp only [s₁, s₂] at h
  rw [universal_point_product, tensor_pair_point_product] at h
  exact h.symm

/-- Conjugating the exact represented morphism by a real point gives an actual
represented affine-group morphism; both Hopf laws are proved above. -/
def realConjugate (t : T.Points ℝ) (f : AffineGroupHopf.Hom S T) :
    AffineGroupHopf.Hom S T :=
  BialgHom.ofAlgHom (realConjugateCoord t f)
    (realConjugateCoord_counit t f) (realConjugateCoord_comul t f)

@[simp] theorem realConjugate_pointsMap (t : T.Points ℝ)
    (f : AffineGroupHopf.Hom S T) {A : Type*} [CommRing A] [Algebra ℝ A]
    (s : S.Points A) :
    pointsMap (realConjugate t f) s =
      Points.mapAlg T (Algebra.ofId ℝ A) t * pointsMap f s *
        (Points.mapAlg T (Algebra.ofId ℝ A) t)⁻¹ :=
  realConjugateCoord_points t f s

/-- Equality on the universal source point determines the represented morphism. -/
theorem ext_of_pointsMap_universal {f g : AffineGroupHopf.Hom S T}
    (h : pointsMap f (Points.ofAlgHom (AlgHom.id ℝ S.Coord)) =
      pointsMap g (Points.ofAlgHom (AlgHom.id ℝ S.Coord))) : f = g := by
  apply AffineGroupHopf.Hom.ext
  intro x
  exact congrArg (fun p : T.Points S.Coord => p x) h

end VasiuICM.AffineGroupHopf.Hom

#print axioms VasiuICM.AffineGroupHopf.Hom.realConjugate
#print axioms VasiuICM.AffineGroupHopf.Hom.realConjugate_pointsMap
#print axioms VasiuICM.AffineGroupHopf.Hom.ext_of_pointsMap_universal
