import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldTensorPackage
import RequestProject.Concrete.LevelModuliNaturalEquiv

/-! # Actual finite-level algebra comparison under coefficient change

The tensor ring already represents the actual coefficient-changed point functor.
Representing uniqueness therefore constructs its algebra equivalence with any
of the original packages for that same functor. -/

set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry
open scoped TensorProduct
universe u

private def sameDatumAlgEquiv {R : Type u} [CommRing R]
    {D : LevelModuli.LevelModuliDatum R}
    (P Q : LevelModuli.LevelModuliPackageAbs R D) : P.B₀ ≃ₐ[R] Q.B₀ :=
  LevelModuli.NaturalEquivConstruction.algEquiv D D
    (fun T _ _ => Equiv.refl (D.Pt T)) (by intros; rfl) Q P

private theorem sameDatumAlgEquiv_univ {R : Type u} [CommRing R]
    {D : LevelModuli.LevelModuliDatum R}
    (P Q : LevelModuli.LevelModuliPackageAbs R D) :
    D.map (sameDatumAlgEquiv P Q).toAlgHom P.univ = Q.univ :=
  LevelModuli.NaturalEquivConstruction.hom_univ D D
    (fun T _ _ => Equiv.refl (D.Pt T)) Q P

private theorem sameDatumAlgEquiv_classify {R : Type u} [CommRing R]
    {D : LevelModuli.LevelModuliDatum R}
    (P Q : LevelModuli.LevelModuliPackageAbs R D)
    {T : Type u} [CommRing T] [Algebra R T] (x : D.Pt T) :
    P.classify x = (Q.classify x).comp (sameDatumAlgEquiv P Q).toAlgHom :=
  LevelModuli.NaturalEquivConstruction.hom_classify D D
    (fun T _ _ => Equiv.refl (D.Pt T)) (by intros; rfl) Q P x

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (n : ℕ) (j₀ : A)

local instance coefficientLevelAlgebra_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

variable (P : LevelModuli.LevelModuliPackageAbs A
  (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A)
    (projectiveCommGroupScheme W) n j₀))
variable (Q : LevelModuli.LevelModuliPackageAbs B
  (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := B)
    (projectiveCommGroupScheme (W.map (algebraMap A B))) n (algebraMap A B j₀)))

/-- The algebra comparison is constructed from the actual universal bases. -/
def coefficientDrinfeldLevelAlgEquiv : Q.B₀ ≃ₐ[B] B ⊗[A] P.B₀ :=
  sameDatumAlgEquiv Q (coefficientDrinfeldTensorPackage (B := B) W n j₀ P)

theorem coefficientDrinfeldLevelAlgEquiv_univ :
    (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := B)
      (projectiveCommGroupScheme (W.map (algebraMap A B))) n (algebraMap A B j₀)).map
        (coefficientDrinfeldLevelAlgEquiv W n j₀ P Q).toAlgHom Q.univ =
      (coefficientDrinfeldTensorPackage (B := B) W n j₀ P).univ :=
  sameDatumAlgEquiv_univ Q (coefficientDrinfeldTensorPackage (B := B) W n j₀ P)

theorem coefficientDrinfeldLevelAlgEquiv_classify
    {T : Type u} [CommRing T] [Algebra B T]
    (x : (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := B)
      (projectiveCommGroupScheme (W.map (algebraMap A B))) n (algebraMap A B j₀)).Pt T) :
    Q.classify x =
      ((coefficientDrinfeldTensorPackage (B := B) W n j₀ P).classify x).comp
        (coefficientDrinfeldLevelAlgEquiv W n j₀ P Q).toAlgHom :=
  sameDatumAlgEquiv_classify Q (coefficientDrinfeldTensorPackage (B := B) W n j₀ P) x

end VasiuICM.WeierstrassCubic
