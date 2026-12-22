import RequestProject.Vasiu.WeierstrassCubicVariableChangeMultiplication
import RequestProject.Crystalline.IntrinsicDrinfeldBasis

/-! # The actual indexed basis sections commute with variable change

Postcomposition by the constructed projective map preserves the original
section multiplication, identity, natural-number multiples and ordered linear
combinations. Consequently the literal tuple used in the graph-product
Drinfeld condition is transported term by term.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) [W.IsElliptic]
variable (v : WeierstrassCurve.VariableChange A)

local notation "G" => projectiveCommGroupScheme W
local notation "Gv" => projectiveCommGroupScheme (v • W)

variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of A))

/-- Actual section postcomposition by the constructed variable change. -/
def variableChangeSection (P : SchemeHomOver t (Gv).hom) :
    SchemeHomOver t (G).hom := by
  change SchemeHomOver t (structureMorphism W)
  refine ⟨P.1 ≫ projectiveVariableChange W v, ?_⟩
  rw [Category.assoc, projectiveVariableChange_over]
  exact P.2

@[simp] theorem variableChangeSection_val (P : SchemeHomOver t (Gv).hom) :
    (variableChangeSection W v t P).1 = P.1 ≫ projectiveVariableChange W v := rfl

theorem variableChangeSection_one :
    variableChangeSection W v t ((Gv).toAnthropicRelativeGroupLaw.one t) =
      (G).toAnthropicRelativeGroupLaw.one t := by
  apply Subtype.ext
  change (t ≫ yOriginSection (v • W)) ≫ projectiveVariableChange W v =
    t ≫ yOriginSection W
  rw [Category.assoc, projectiveVariableChange_origin_of_addition]

@[reassoc] private theorem variableChangeBasisLift_fst
    (U : WeierstrassCurve A) [U.IsElliptic] {X : Scheme.{u}}
    (l r : X ⟶ (projectiveCommGroupScheme U).carrier)
    (h : l ≫ (projectiveCommGroupScheme U).hom =
      r ≫ (projectiveCommGroupScheme U).hom) :
    pullback.lift l r h ≫ pullback.fst (structureMorphism U) (structureMorphism U) = l :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem variableChangeBasisLift_snd
    (U : WeierstrassCurve A) [U.IsElliptic] {X : Scheme.{u}}
    (l r : X ⟶ (projectiveCommGroupScheme U).carrier)
    (h : l ≫ (projectiveCommGroupScheme U).hom =
      r ≫ (projectiveCommGroupScheme U).hom) :
    pullback.lift l r h ≫ pullback.snd (structureMorphism U) (structureMorphism U) = r :=
  pullback.lift_snd _ _ _

private theorem variableChangeSection_pair
    (P Q : SchemeHomOver t (Gv).hom) :
    pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫ projectiveSquareVariableChange W v =
      pullback.lift (variableChangeSection W v t P).1
        (variableChangeSection W v t Q).1
        ((variableChangeSection W v t P).2.trans
          (variableChangeSection W v t Q).2.symm) := by
  apply pullback.hom_ext
  · change (pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫
        projectiveSquareVariableChange W v) ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = _
    simp only [Category.assoc, projectiveSquareVariableChange_fst,
      variableChangeBasisLift_fst_assoc, variableChangeBasisLift_fst, variableChangeSection_val]
  · change (pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫
        projectiveSquareVariableChange W v) ≫
        pullback.snd (structureMorphism W) (structureMorphism W) = _
    simp only [Category.assoc, projectiveSquareVariableChange_snd,
      variableChangeBasisLift_snd_assoc, variableChangeBasisLift_snd, variableChangeSection_val]

theorem variableChangeSection_mul (P Q : SchemeHomOver t (Gv).hom) :
    variableChangeSection W v t ((Gv).toAnthropicRelativeGroupLaw.mul t P Q) =
      (G).toAnthropicRelativeGroupLaw.mul t
        (variableChangeSection W v t P) (variableChangeSection W v t Q) := by
  apply Subtype.ext
  change (pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫
      projectiveAddition (v • W)) ≫ projectiveVariableChange W v =
    pullback.lift (variableChangeSection W v t P).1
      (variableChangeSection W v t Q).1
      ((variableChangeSection W v t P).2.trans
        (variableChangeSection W v t Q).2.symm) ≫ projectiveAddition W
  rw [Category.assoc, projectiveAddition_variableChange, ← Category.assoc,
    variableChangeSection_pair]

theorem variableChangeSection_nsmul (n : ℕ) (P : SchemeHomOver t (Gv).hom) :
    variableChangeSection W v t ((Gv).toAnthropicRelativeGroupLaw.nsmul t n P) =
      (G).toAnthropicRelativeGroupLaw.nsmul t n (variableChangeSection W v t P) := by
  induction n with
  | zero =>
    simpa only [RelativeGroupLaw.nsmul_zero] using! variableChangeSection_one W v t
  | succ n ih =>
    rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_succ,
      variableChangeSection_mul, ih]

theorem variableChangeSection_linComb (P Q : SchemeHomOver t (Gv).hom) (a b : ℕ) :
    variableChangeSection W v t
        ((Gv).toAnthropicRelativeGroupLaw.linCombOver t P Q a b) =
      (G).toAnthropicRelativeGroupLaw.linCombOver t
        (variableChangeSection W v t P) (variableChangeSection W v t Q) a b := by
  simp only [RelativeGroupLaw.linCombOver, variableChangeSection_mul,
    variableChangeSection_nsmul]

/-- Every original indexed combination is transported as an actual section. -/
@[reassoc] theorem basisTupleOver_projectiveVariableChange (n : ℕ)
    (P Q : SchemeHomOver t (Gv).hom) (i : Fin (n * n)) :
    (Gv).toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i ≫
        projectiveVariableChange W v =
      (G).toAnthropicRelativeGroupLaw.basisTupleOver n t
        (variableChangeSection W v t P) (variableChangeSection W v t Q) i :=
  congrArg (fun Z : SchemeHomOver t (G).hom => Z.1)
    (variableChangeSection_linComb W v t P Q (i.val / n) (i.val % n))

end VasiuICM.WeierstrassCubic
