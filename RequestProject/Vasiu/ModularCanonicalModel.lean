import RequestProject.Bridge.TauCetiArtin
import RequestProject.Vasiu.ModularCMPoint
import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Canonical models of the modular Shimura varieties

Roadmap step 3, for `(GL₂, H^±)`; the reflex field is `ℚ`. This file **defines** the canonical model
of the tower `GL₂(ℚ) \ (H^± × GL₂(𝔸_f)) / K`, following Milne, *Introduction to Shimura varieties*,
Definitions 12.8–12.10 (Deligne, *Travaux de Shimura*, 3.13):

* `SatisfiesReciprocity U`: for every special point `J`, with imaginary quadratic field `E ⊂ ℂ`,
  every `σ ∈ Aut(ℂ/E)` and every finite idele `s` of `E` with `art_E(s) = σ|E^ab`,
  `σ [J, a] = [J, s·a]`. Here `art_E` is the actual global Artin map (geometric normalisation, as
  in Milne (59)), not a map supplied by the user, and `s` acts through the reflex norm;
* `IsHolomorphicUniformization U`: regular functions pull back to holomorphic functions of the
  coordinate `τ` of `H^± = ℂ ∖ ℝ`;
* `IsCanonicalModel 𝓛 X U`: smooth separated finite type `ℚ`-schemes `X K` for the levels `K` in
  `𝓛`, with holomorphic uniformizations satisfying reciprocity, on which right translation by
  `GL₂(𝔸_f)` is given by morphisms over `ℚ`.

No model is constructed here, and no existence or uniqueness is claimed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace VasiuICM.CanonicalShimuraModel

open ModularCurveShimura

/-- The class of `(J, a)` in `GL₂(ℚ) \ (H^± × GL₂(𝔸_f)) / K`. -/
def shimuraPoint (K : Subgroup FiniteAdelicGL2) (J : HodgeDomain) (a : FiniteAdelicGL2) :
    ComplexShimuraPoints K :=
  Quotient.mk (complexUniformizationSetoid K) (J, a)

variable {K : Subgroup FiniteAdelicGL2} {X : RationalScheme}

/-- **Reciprocity at special points.** `E`, its embedding in `ℂ` and `J` are carried by `P`. The
automorphism `σ` of `ℂ` is compared with `τ ∈ Gal(Ē/E)` through an embedding `j` of `Ē` extending
that of `E`; the condition is `σ|Ē = τ` and `τ|E^ab = art_E(s)`. -/
def SatisfiesReciprocity (U : ComplexUniformization K X) : Prop :=
  ∀ (P : ModularCMPoint) (j : AlgebraicClosure P.E →+* ℂ),
    (∀ e : P.E, j (algebraMap P.E (AlgebraicClosure P.E) e) = P.embedding e) →
    ∀ (τ : AlgebraicClosure P.E ≃ₐ[P.E] AlgebraicClosure P.E) (σ : ComplexGalois),
      (∀ x, σ (j x) = j (τ x)) →
    ∀ s : (FiniteAdeles ⊗[ℚ] P.E)ˣ,
      (QuotientGroup.mk (τ : Field.absoluteGaloisGroup P.E) :
        Field.absoluteGaloisGroupAbelianization P.E) =
        TauCetiBridge.finiteArtinMap P.E s →
      ∀ a : FiniteAdelicGL2,
        σ • U.equiv (shimuraPoint K P.J a) = U.equiv (shimuraPoint K P.J (P.adelicAction s * a))

/-- The matrix carrying `-i` to `τ`. -/
def hodgeCoordinateMatrix (τ : {τ : ℂ // τ.im ≠ 0}) : RealGL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-τ.1.im, τ.1.re; 0, 1] (by
    simpa [Matrix.det_fin_two] using τ.2)

/-- The point of `H^±` with coordinate `τ ∈ ℂ ∖ ℝ`: the complex structure `J` on `ℝ²` for which the
line `F⁰`, on which `J` acts by `-i`, is spanned by `(τ, 1)` (`hodgePointOfCoordinate_mulVec`). -/
def hodgePointOfCoordinate (τ : {τ : ℂ // τ.im ≠ 0}) : HodgeDomain :=
  ⟨hodgeCoordinateMatrix τ * hImaginaryMatrix * (hodgeCoordinateMatrix τ)⁻¹,
    hodgeCoordinateMatrix τ, rfl⟩

/-- The matrix of the complex structure with coordinate `τ = x + iy`. -/
theorem hodgePointOfCoordinate_matrix (τ : {τ : ℂ // τ.im ≠ 0}) :
    ((hodgePointOfCoordinate τ).1 : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-(τ.1.re / τ.1.im), (τ.1.re ^ 2 + τ.1.im ^ 2) / τ.1.im;
        -(1 / τ.1.im), τ.1.re / τ.1.im] := by
  have hy := τ.2
  have h : hodgeCoordinateMatrix τ * hImaginaryMatrix =
      Matrix.GeneralLinearGroup.mkOfDetNeZero
        !![-(τ.1.re / τ.1.im), (τ.1.re ^ 2 + τ.1.im ^ 2) / τ.1.im;
          -(1 / τ.1.im), τ.1.re / τ.1.im] (by
            rw [Matrix.det_fin_two_of]
            have : -(τ.1.re / τ.1.im) * (τ.1.re / τ.1.im) -
                (τ.1.re ^ 2 + τ.1.im ^ 2) / τ.1.im * -(1 / τ.1.im) = 1 := by
              field_simp
              ring
            rw [this]
            exact one_ne_zero) * hodgeCoordinateMatrix τ := by
    apply Units.ext
    rw [hImaginaryMatrix_eq_complexMultiplication]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hodgeCoordinateMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero, complexUnitsToGL2,
        complexImaginaryUnit, complexMultiplicationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  change ((hodgeCoordinateMatrix τ * hImaginaryMatrix * (hodgeCoordinateMatrix τ)⁻¹ : RealGL2) :
    Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [h, mul_inv_cancel_right]
  rfl

/-- The coordinate is the Hodge filtration: `F⁰ = ℂ·(τ, 1)` is the `(-i)`-eigenspace of `J`. -/
theorem hodgePointOfCoordinate_mulVec (τ : {τ : ℂ // τ.im ≠ 0}) :
    (((hodgePointOfCoordinate τ).1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)).mulVec
      ![τ.1, 1] = -Complex.I • ![τ.1, 1] := by
  have hy : (τ.1.im : ℂ) ≠ 0 := by exact_mod_cast τ.2
  have hτ : τ.1 = (τ.1.re : ℂ) + (τ.1.im : ℂ) * Complex.I := (Complex.re_add_im τ.1).symm
  rw [hodgePointOfCoordinate_matrix]
  generalize τ.1.re = x at hτ ⊢
  generalize τ.1.im = y at hy hτ ⊢
  rw [hτ]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    linear_combination ((y : ℂ) ^ 2) * Complex.I_sq
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring

/-- Regular functions on the model are holomorphic functions of the coordinate `τ`: for every
affine open chart `i : Spec A ⟶ X` and every `a`, the set of `τ` whose point `[J_τ, a]` lies in the
chart is open, and every `f ∈ A` is a holomorphic function of `τ` there. -/
def IsHolomorphicUniformization (U : ComplexUniformization K X) : Prop :=
  ∀ (a : FiniteAdelicGL2) (A : CommRingCat.{0}) (i : Spec A ⟶ X.left) [IsOpenImmersion i],
    let D : Set ℂ := {τ | ∃ h : τ.im ≠ 0, ∃ φ : A ⟶ CommRingCat.of ℂ,
      Spec.map φ ≫ i = (U.equiv (shimuraPoint K (hodgePointOfCoordinate ⟨τ, h⟩) a)).1}
    IsOpen D ∧ ∀ f : A, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧
      ∀ (τ : ℂ) (h : τ.im ≠ 0) (φ : A ⟶ CommRingCat.of ℂ),
        Spec.map φ ≫ i = (U.equiv (shimuraPoint K (hodgePointOfCoordinate ⟨τ, h⟩) a)).1 →
          φ.hom f = F τ

/-- **Canonical model of the modular tower** at a family `𝓛` of levels. -/
structure IsCanonicalModel (𝓛 : Set (Subgroup FiniteAdelicGL2)) (X : 𝓛 → RationalScheme)
    (U : ∀ K : 𝓛, ComplexUniformization K.1 (X K)) : Prop where
  /-- Each model is smooth over `ℚ`. -/
  smooth : ∀ K, Smooth (X K).hom
  /-- Each model is separated. -/
  separated : ∀ K, IsSeparated (X K).hom
  /-- Each model is quasi-compact, so of finite type. -/
  quasiCompact : ∀ K, QuasiCompact (X K).hom
  /-- The uniformization is holomorphic. -/
  holomorphic : ∀ K, IsHolomorphicUniformization (U K)
  /-- Right translation by `g ∈ GL₂(𝔸_f)` is a morphism over `ℚ`. -/
  hecke : ∀ (K K' : 𝓛) (g : FiniteAdelicGL2), (∀ k ∈ K.1, g⁻¹ * k * g ∈ K'.1) →
    ∃ T : (X K).left ⟶ (X K').left, T ≫ (X K').hom = (X K).hom ∧
      ∀ (J : HodgeDomain) (a : FiniteAdelicGL2),
        ((U K).equiv (shimuraPoint K.1 J a)).1 ≫ T =
          ((U K').equiv (shimuraPoint K'.1 J (a * g))).1
  /-- Galois acts on special points by the reciprocity law. -/
  reciprocity : ∀ K, SatisfiesReciprocity (U K)

end VasiuICM.CanonicalShimuraModel
#print axioms VasiuICM.CanonicalShimuraModel.IsCanonicalModel
#print axioms VasiuICM.CanonicalShimuraModel.hodgePointOfCoordinate_mulVec
