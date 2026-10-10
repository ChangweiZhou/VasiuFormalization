import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldTensorAlgebra
import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldPoints
import RequestProject.Crystalline.DrinfeldLevelPackagePoints

/-! # Actual universal points and classifiers on the coefficient tensor ring

The universal point is the inverse coefficient transport of the original
universal point along the right tensor inclusion. Every classifier is the
actual tensor extension of the original classifier of the transported point.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem coefficientDrinfeldTensorLift_comp_right
    (K : Type u) [CommRing K] [Algebra A K]
    {T : Type u} [CommRing T] [Algebra B T]
    (φ : letI : Algebra A T :=
      ((algebraMap B T).comp (algebraMap A B)).toAlgebra
      K →ₐ[A] T) :
    letI : Algebra A (B ⊗[A] K) :=
      ((algebraMap B (B ⊗[A] K)).comp (algebraMap A B)).toAlgebra
    letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
    (coefficientDrinfeldTestAlgHom (algebraMap A B)
      (coefficientDrinfeldTensorLift (A := A) (B := B) K φ)).comp
        (coefficientDrinfeldTensorRight (A := A) (B := B) K) = φ := by
  letI : Algebra A (B ⊗[A] K) :=
    ((algebraMap B (B ⊗[A] K)).comp (algebraMap A B)).toAlgebra
  letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  apply AlgHom.ext
  intro k
  change coefficientDrinfeldTensorLift (A := A) (B := B) K φ
    (coefficientDrinfeldTensorRight (A := A) (B := B) K k) = φ k
  rw [coefficientDrinfeldTensorRight_apply, coefficientDrinfeldTensorLift_one_tmul]

local instance coefficientTensor_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

variable (W : WeierstrassCurve A) [W.IsElliptic] (n : ℕ) (j₀ : A)
variable (P : LevelModuli.LevelModuliPackageAbs A
  (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A)
    (projectiveCommGroupScheme W) n j₀))

/-- The actual coefficient-changed universal basis on the literal tensor ring. -/
def coefficientDrinfeldTensorUniversalPoint :
    (projectiveCommGroupScheme (W.map (algebraMap A B))).DrinfeldPoints (R := B)
      n (B ⊗[A] P.B₀) := by
  letI : Algebra A (B ⊗[A] P.B₀) :=
    ((algebraMap B (B ⊗[A] P.B₀)).comp (algebraMap A B)).toAlgebra
  exact (coefficientDrinfeldPointsEquiv W (algebraMap A B) n (B ⊗[A] P.B₀)).symm
    ((projectiveCommGroupScheme W).drinfeldPointMap (R := A) n
      (coefficientDrinfeldTensorRight (A := A) (B := B) P.B₀)
      ((projectiveCommGroupScheme W).drinfeldUniversalPoint (A := A) n j₀ P))

theorem coefficientDrinfeldTensorUniversalPoint_equiv :
    letI : Algebra A (B ⊗[A] P.B₀) :=
      ((algebraMap B (B ⊗[A] P.B₀)).comp (algebraMap A B)).toAlgebra
    coefficientDrinfeldPointsEquiv W (algebraMap A B) n (B ⊗[A] P.B₀)
      (coefficientDrinfeldTensorUniversalPoint (B := B) W n j₀ P) =
    (projectiveCommGroupScheme W).drinfeldPointMap (R := A) n
      (coefficientDrinfeldTensorRight (A := A) (B := B) P.B₀)
      ((projectiveCommGroupScheme W).drinfeldUniversalPoint (A := A) n j₀ P) := by
  letI : Algebra A (B ⊗[A] P.B₀) :=
    ((algebraMap B (B ⊗[A] P.B₀)).comp (algebraMap A B)).toAlgebra
  exact Equiv.apply_symm_apply _ _

/-- Extend the original classifier of the actual transported point. -/
def coefficientDrinfeldTensorClassify
    {T : Type u} [CommRing T] [Algebra B T]
    (x : (projectiveCommGroupScheme (W.map (algebraMap A B))).DrinfeldPoints (R := B) n T) :
    (B ⊗[A] P.B₀) →ₐ[B] T := by
  letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  exact coefficientDrinfeldTensorLift (A := A) (B := B) P.B₀
    ((projectiveCommGroupScheme W).classifyDrinfeldPoint (A := A) n j₀ P
      (coefficientDrinfeldPointsEquiv W (algebraMap A B) n T x))

theorem coefficientDrinfeldTensorClassify_comp_right
    {T : Type u} [CommRing T] [Algebra B T]
    (x : (projectiveCommGroupScheme (W.map (algebraMap A B))).DrinfeldPoints (R := B) n T) :
    letI : Algebra A (B ⊗[A] P.B₀) :=
      ((algebraMap B (B ⊗[A] P.B₀)).comp (algebraMap A B)).toAlgebra
    letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
    (coefficientDrinfeldTestAlgHom (algebraMap A B)
      (coefficientDrinfeldTensorClassify (B := B) W n j₀ P x)).comp
        (coefficientDrinfeldTensorRight (A := A) (B := B) P.B₀) =
      (projectiveCommGroupScheme W).classifyDrinfeldPoint (A := A) n j₀ P
        (coefficientDrinfeldPointsEquiv W (algebraMap A B) n T x) := by
  letI : Algebra A (B ⊗[A] P.B₀) :=
    ((algebraMap B (B ⊗[A] P.B₀)).comp (algebraMap A B)).toAlgebra
  letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  exact coefficientDrinfeldTensorLift_comp_right (A := A) (B := B) P.B₀ _

theorem coefficientDrinfeldTensorPointMap_equiv
    {T : Type u} [CommRing T] [Algebra B T]
    (φ : (B ⊗[A] P.B₀) →ₐ[B] T) :
    letI : Algebra A (B ⊗[A] P.B₀) :=
      ((algebraMap B (B ⊗[A] P.B₀)).comp (algebraMap A B)).toAlgebra
    letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
    coefficientDrinfeldPointsEquiv W (algebraMap A B) n T
      ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldPointMap (R := B) n φ
        (coefficientDrinfeldTensorUniversalPoint (B := B) W n j₀ P)) =
    (projectiveCommGroupScheme W).drinfeldPointMap (R := A) n
      ((coefficientDrinfeldTestAlgHom (algebraMap A B) φ).comp
        (coefficientDrinfeldTensorRight (A := A) (B := B) P.B₀))
      ((projectiveCommGroupScheme W).drinfeldUniversalPoint (A := A) n j₀ P) := by
  letI : Algebra A (B ⊗[A] P.B₀) :=
    ((algebraMap B (B ⊗[A] P.B₀)).comp (algebraMap A B)).toAlgebra
  letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  rw [coefficientDrinfeldPointsEquiv_map, coefficientDrinfeldTensorUniversalPoint_equiv]
  exact ((projectiveCommGroupScheme W).drinfeldPointMap_comp (R := A) n
    (coefficientDrinfeldTensorRight (A := A) (B := B) P.B₀)
    (coefficientDrinfeldTestAlgHom (algebraMap A B) φ)
    ((projectiveCommGroupScheme W).drinfeldUniversalPoint (A := A) n j₀ P)).symm

theorem coefficientDrinfeldTensor_map_classify
    {T : Type u} [CommRing T] [Algebra B T]
    (x : (projectiveCommGroupScheme (W.map (algebraMap A B))).DrinfeldPoints (R := B) n T) :
    (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldPointMap (R := B) n
      (coefficientDrinfeldTensorClassify (B := B) W n j₀ P x)
      (coefficientDrinfeldTensorUniversalPoint (B := B) W n j₀ P) = x := by
  letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  apply (coefficientDrinfeldPointsEquiv W (algebraMap A B) n T).injective
  rw [coefficientDrinfeldTensorPointMap_equiv, coefficientDrinfeldTensorClassify_comp_right]
  exact (projectiveCommGroupScheme W).map_classifyDrinfeldPoint (A := A) n j₀ P _

theorem coefficientDrinfeldTensor_classify_unique
    {T : Type u} [CommRing T] [Algebra B T]
    (x : (projectiveCommGroupScheme (W.map (algebraMap A B))).DrinfeldPoints (R := B) n T)
    (φ : (B ⊗[A] P.B₀) →ₐ[B] T)
    (h : (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldPointMap (R := B) n φ
      (coefficientDrinfeldTensorUniversalPoint (B := B) W n j₀ P) = x) :
    φ = coefficientDrinfeldTensorClassify (B := B) W n j₀ P x := by
  letI : Algebra A (B ⊗[A] P.B₀) :=
    ((algebraMap B (B ⊗[A] P.B₀)).comp (algebraMap A B)).toAlgebra
  letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  have hmap : (projectiveCommGroupScheme W).drinfeldPointMap (R := A) n
      ((coefficientDrinfeldTestAlgHom (algebraMap A B) φ).comp
        (coefficientDrinfeldTensorRight (A := A) (B := B) P.B₀))
      ((projectiveCommGroupScheme W).drinfeldUniversalPoint (A := A) n j₀ P) =
      coefficientDrinfeldPointsEquiv W (algebraMap A B) n T x := by
    rw [← coefficientDrinfeldTensorPointMap_equiv, h]
  have hφ := (projectiveCommGroupScheme W).classifyDrinfeldPoint_unique (A := A) n j₀ P
    (coefficientDrinfeldPointsEquiv W (algebraMap A B) n T x)
    ((coefficientDrinfeldTestAlgHom (algebraMap A B) φ).comp
      (coefficientDrinfeldTensorRight (A := A) (B := B) P.B₀)) hmap
  have hclass := coefficientDrinfeldTensorClassify_comp_right (B := B) W n j₀ P x
  apply coefficientDrinfeldTensorHom_ext (A := A) (B := B) P.B₀
  intro k
  exact (AlgHom.congr_fun hφ k).trans (AlgHom.congr_fun hclass k).symm

end VasiuICM.WeierstrassCubic
