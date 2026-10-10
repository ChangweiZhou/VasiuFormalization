import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldTensorClassifiers

/-! # The actual coefficient-changed level is represented by the tensor ring

The constructed universal basis and its unique classifiers give the original
intrinsic Drinfeld datum a representing package whose algebra is literally
the tensor product. Finiteness follows from ordinary finite module base change.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry
open scoped TensorProduct

universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

local instance coefficientTensorPackage_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

variable (W : WeierstrassCurve A) [W.IsElliptic] (n : ℕ) (j₀ : A)
variable (P : LevelModuli.LevelModuliPackageAbs A
  (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A)
    (projectiveCommGroupScheme W) n j₀))

/-- The tensor ring represents the actual coefficient-changed basis functor. -/
def coefficientDrinfeldTensorPackage :
    LevelModuli.LevelModuliPackageAbs B
      (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := B)
        (projectiveCommGroupScheme (W.map (algebraMap A B))) n (algebraMap A B j₀)) where
  B₀ := B ⊗[A] P.B₀
  instCommRing := inferInstance
  instAlgebra := inferInstance
  univ := coefficientDrinfeldTensorUniversalPoint (B := B) W n j₀ P
  represents := by
    intro T instT algT x
    change (projectiveCommGroupScheme (W.map (algebraMap A B))).DrinfeldPoints (R := B)
      n T at x
    refine ⟨coefficientDrinfeldTensorClassify (B := B) W n j₀ P x, ?_, ?_⟩
    · exact coefficientDrinfeldTensor_map_classify (B := B) W n j₀ P x
    · intro φ hφ
      exact coefficientDrinfeldTensor_classify_unique (B := B) W n j₀ P x φ hφ

@[simp] theorem coefficientDrinfeldTensorPackage_ring :
    (coefficientDrinfeldTensorPackage (B := B) W n j₀ P).B₀ = B ⊗[A] P.B₀ := rfl

/-- A finite original representing algebra remains finite after coefficient change. -/
theorem coefficientDrinfeldTensorPackage_finite [Module.Finite A P.B₀] :
    Module.Finite B (coefficientDrinfeldTensorPackage (B := B) W n j₀ P).B₀ := by
  change Module.Finite B (B ⊗[A] P.B₀)
  exact coefficientDrinfeldTensor_finite (A := A) (B := B) P.B₀

end VasiuICM.WeierstrassCubic
