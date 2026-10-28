import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X Y S T : Scheme.{u}}

/-- Base change of the SAME actual morphism over S. Both source and target
are literal pullbacks, with no identification of independently chosen models. -/
def overMorphismBaseChange (p : X ⟶ S) (q : Y ⟶ S) (g : X ⟶ Y)
    (hover : g ≫ q = p) (f : T ⟶ S) : pullback p f ⟶ pullback q f :=
  pullback.lift (pullback.fst p f ≫ g) (pullback.snd p f)
    (by rw [Category.assoc,hover,pullback.condition])

@[reassoc (attr := simp)] theorem overMorphismBaseChange_fst
    (p : X ⟶ S) (q : Y ⟶ S) (g : X ⟶ Y) (hover : g ≫ q = p) (f : T ⟶ S) :
    overMorphismBaseChange p q g hover f ≫ pullback.fst q f = pullback.fst p f ≫ g :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] theorem overMorphismBaseChange_snd
    (p : X ⟶ S) (q : Y ⟶ S) (g : X ⟶ Y) (hover : g ≫ q = p) (f : T ⟶ S) :
    overMorphismBaseChange p q g hover f ≫ pullback.snd q f = pullback.snd p f :=
  pullback.lift_snd ..

theorem overMorphismBaseChange_isPullback
    (p : X ⟶ S) (q : Y ⟶ S) (g : X ⟶ Y) (hover : g ≫ q = p) (f : T ⟶ S) :
    IsPullback (overMorphismBaseChange p q g hover f) (pullback.fst p f)
      (pullback.fst q f) g := by
  have H : IsPullback
      (overMorphismBaseChange p q g hover f ≫ pullback.snd q f)
      (pullback.fst p f) f (g ≫ q) := by
    rw [overMorphismBaseChange_snd,hover]
    exact (IsPullback.of_hasPullback p f).flip
  exact H.of_right (overMorphismBaseChange_fst p q g hover f)
    (IsPullback.of_hasPullback q f).flip

/-- The actual residue-field point becomes a section of its base-changed
target over that SAME residue field. -/
def overMorphismResidueSection (q : Y ⟶ S) (y : Y) :
    Spec (Y.residueField y) ⟶ pullback q (Y.fromSpecResidueField y ≫ q) :=
  pullback.lift (Y.fromSpecResidueField y) (𝟙 _) (by simp)

@[reassoc (attr := simp)] theorem overMorphismResidueSection_fst (q : Y ⟶ S) (y : Y) :
    overMorphismResidueSection q y ≫ pullback.fst q (Y.fromSpecResidueField y ≫ q) =
      Y.fromSpecResidueField y := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem overMorphismResidueSection_snd (q : Y ⟶ S) (y : Y) :
    overMorphismResidueSection q y ≫ pullback.snd q (Y.fromSpecResidueField y ≫ q) =
      𝟙 _ := pullback.lift_snd ..

/-- Map from the ORIGINAL target fibre to the literal base-changed source. -/
def overMorphismFiberToBaseChange (p : X ⟶ S) (q : Y ⟶ S) (g : X ⟶ Y)
    (hover : g ≫ q = p) (y : Y) :
    g.fiber y ⟶ pullback p (Y.fromSpecResidueField y ≫ q) :=
  pullback.lift (g.fiberι y) (g.fiberToSpecResidueField y) (by
    rw [← hover,← Category.assoc]
    change (pullback.fst g (Y.fromSpecResidueField y) ≫ g) ≫ q = _
    rw [pullback.condition,Category.assoc]
    rfl)

@[reassoc (attr := simp)] theorem overMorphismFiberToBaseChange_fst
    (p : X ⟶ S) (q : Y ⟶ S) (g : X ⟶ Y) (hover : g ≫ q = p) (y : Y) :
    overMorphismFiberToBaseChange p q g hover y ≫
      pullback.fst p (Y.fromSpecResidueField y ≫ q) = g.fiberι y := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem overMorphismFiberToBaseChange_snd
    (p : X ⟶ S) (q : Y ⟶ S) (g : X ⟶ Y) (hover : g ≫ q = p) (y : Y) :
    overMorphismFiberToBaseChange p q g hover y ≫
      pullback.snd p (Y.fromSpecResidueField y ≫ q) = g.fiberToSpecResidueField y :=
  pullback.lift_snd ..

/-- The ORIGINAL target fibre is cartesian over the residue-field section
of the SAME base-changed morphism. This supplies scheme-theoretic fibres,
not merely equality of their underlying point sets. -/
theorem overMorphismFiberToBaseChange_isPullback
    (p : X ⟶ S) (q : Y ⟶ S) (g : X ⟶ Y) (hover : g ≫ q = p) (y : Y) :
    IsPullback (overMorphismFiberToBaseChange p q g hover y)
      (g.fiberToSpecResidueField y)
      (overMorphismBaseChange p q g hover (Y.fromSpecResidueField y ≫ q))
      (overMorphismResidueSection q y) := by
  have hc : overMorphismFiberToBaseChange p q g hover y ≫
      overMorphismBaseChange p q g hover (Y.fromSpecResidueField y ≫ q) =
      g.fiberToSpecResidueField y ≫ overMorphismResidueSection q y := by
    apply pullback.hom_ext
    · simp only [Category.assoc,overMorphismBaseChange_fst,
        overMorphismFiberToBaseChange_fst_assoc,overMorphismResidueSection_fst]
      exact pullback.condition
    · simp only [Category.assoc,overMorphismBaseChange_snd,
        overMorphismFiberToBaseChange_snd,overMorphismResidueSection_snd,Category.comp_id]
  have H : IsPullback
      (overMorphismFiberToBaseChange p q g hover y ≫
        pullback.fst p (Y.fromSpecResidueField y ≫ q))
      (g.fiberToSpecResidueField y) g
      (overMorphismResidueSection q y ≫ pullback.fst q (Y.fromSpecResidueField y ≫ q)) := by
    rw [overMorphismFiberToBaseChange_fst,overMorphismResidueSection_fst]
    exact IsPullback.of_hasPullback g (Y.fromSpecResidueField y)
  exact H.of_right hc
    (overMorphismBaseChange_isPullback p q g hover (Y.fromSpecResidueField y ≫ q)).flip

end VasiuICM
#print axioms VasiuICM.overMorphismBaseChange_isPullback
#print axioms VasiuICM.overMorphismFiberToBaseChange_isPullback
