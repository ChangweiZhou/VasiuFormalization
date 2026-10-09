import RequestProject.Vasiu.WeierstrassCubicTorsionCoefficient
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! # Coefficient change preserves the literal section combinations

The already proved origin, addition and multiplier compatibility act on the
actual represented section group. This keeps geometric bases on the original
relative curve and on its original divisor-basis functor.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.WeierstrassCubic

variable {A B : Type u} [CommRing A] [CommRing B]
  (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B)
local notation "S" => Spec (CommRingCat.of B)
local notation "t" => Spec.map (CommRingCat.ofHom f)
local notation "G" => projectiveCommGroupScheme W
local notation "Gf" => projectiveCommGroupScheme (W.map f)
local notation "c" => projectiveCoefficientMap W f

def coefficientSection (P : SchemeHomOver (𝟙 S) (Gf).hom) :
    SchemeHomOver t (G).hom :=
  ⟨P.1 ≫ c, by
    change (P.1 ≫ c) ≫ structureMorphism W = t
    rw [Category.assoc, projectiveCoefficientMap_over, ← Category.assoc]
    change (P.1 ≫ (Gf).hom) ≫ t = t
    rw [P.2, Category.id_comp]⟩

theorem coefficientSection_one :
    coefficientSection W f ((Gf).toAnthropicRelativeGroupLaw.one (𝟙 S)) =
      (G).toAnthropicRelativeGroupLaw.one t := by
  apply Subtype.ext
  change ((𝟙 S) ≫ yOriginSection (W.map f)) ≫ c = t ≫ yOriginSection W
  rw [Category.id_comp, yOriginSection_projectiveCoefficientMap]

@[reassoc] private theorem sectionLift_fst (V : WeierstrassCurve B) [V.IsElliptic]
    (P Q : SchemeHomOver (𝟙 S) (projectiveCommGroupScheme V).hom) :
    pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫
      pullback.fst (structureMorphism V) (structureMorphism V) = P.1 :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem sectionLift_snd (V : WeierstrassCurve B) [V.IsElliptic]
    (P Q : SchemeHomOver (𝟙 S) (projectiveCommGroupScheme V).hom) :
    pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫
      pullback.snd (structureMorphism V) (structureMorphism V) = Q.1 :=
  pullback.lift_snd _ _ _

theorem coefficientSection_mul (P Q : SchemeHomOver (𝟙 S) (Gf).hom) :
    coefficientSection W f ((Gf).toAnthropicRelativeGroupLaw.mul (𝟙 S) P Q) =
      (G).toAnthropicRelativeGroupLaw.mul t
        (coefficientSection W f P) (coefficientSection W f Q) := by
  apply Subtype.ext
  change (pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫
      projectiveAddition (W.map f)) ≫ c =
    pullback.lift (P.1 ≫ c) (Q.1 ≫ c)
      ((coefficientSection W f P).2.trans (coefficientSection W f Q).2.symm) ≫
        projectiveAddition W
  rw [Category.assoc, projectiveAddition_coefficient, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, projectiveSquareCoefficientMap_fst, sectionLift_fst_assoc]
    exact (pullback.lift_fst _ _ _).symm
  · simp only [Category.assoc, projectiveSquareCoefficientMap_snd, sectionLift_snd_assoc]
    exact (pullback.lift_snd _ _ _).symm

theorem coefficientSection_nsmul (m : ℕ) (P : SchemeHomOver (𝟙 S) (Gf).hom) :
    coefficientSection W f ((Gf).toAnthropicRelativeGroupLaw.nsmul (𝟙 S) m P) =
      (G).toAnthropicRelativeGroupLaw.nsmul t m (coefficientSection W f P) := by
  induction m with
  | zero => exact coefficientSection_one W f
  | succ m ih =>
    rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_succ,
      coefficientSection_mul, ih]

theorem coefficientSection_linComb (P Q : SchemeHomOver (𝟙 S) (Gf).hom) (a b : ℕ) :
    coefficientSection W f ((Gf).toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) P Q a b) =
      (G).toAnthropicRelativeGroupLaw.linCombOver t
        (coefficientSection W f P) (coefficientSection W f Q) a b := by
  simp only [RelativeGroupLaw.linCombOver, coefficientSection_mul, coefficientSection_nsmul]

@[reassoc] theorem basisTuple_coefficient (n : ℕ)
    (P Q : SchemeHomOver (𝟙 S) (Gf).hom) (i : Fin (n * n)) :
    (Gf).toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q i ≫ c =
      (G).toAnthropicRelativeGroupLaw.basisTupleOver n t
        (coefficientSection W f P) (coefficientSection W f Q) i :=
  congrArg Subtype.val (coefficientSection_linComb W f P Q (i.val / n) (i.val % n))

end VasiuICM.WeierstrassCubic
