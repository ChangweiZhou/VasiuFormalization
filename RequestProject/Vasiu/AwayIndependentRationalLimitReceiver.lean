import RequestProject.Vasiu.AwayIndependentRationalLimitReindexIso

/-! Native universal property on the independent numerical prime-to-p diagram. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ)

def awayIndependentRationalSchemeDiagram :=
  (awayIndependentRationalRingDiagram p).op ⋙ Scheme.Spec

def awayIndependentRationalLimitCone : Cone (awayIndependentRationalSchemeDiagram p) :=
  Scheme.Spec.mapCone (colimit.cocone (awayIndependentRationalRingDiagram p)).op

def awayIndependentRationalLimitCone_isLimit : IsLimit (awayIndependentRationalLimitCone p) :=
  isLimitOfPreserves Scheme.Spec (colimit.isColimit (awayIndependentRationalRingDiagram p)).op

abbrev awayIndependentRationalStage (i : AwayRationalDrinfeldIndex p) :=
  originalPrescribedDrinfeldAlgebra ℚ i.toRational.val i.toRational.property

def awayIndependentRationalTransition {i j : AwayRationalDrinfeldIndex p} (h : i ≤ j) :=
  originalPrescribedDrinfeldTransitionMap ℚ (show i.toRational.val ≤ j.toRational.val from h)
    i.three_dvd (awayIndependentRationalStage p i) (awayIndependentRationalStage p j)

theorem awayIndependentRationalSchemeDiagram_map
    {i j : AwayRationalDrinfeldIndex p} (h : i ≤ j) :
    (awayIndependentRationalSchemeDiagram p).map (homOfLE h).op =
      awayIndependentRationalTransition p h := by
  change Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition ℚ
    (show i.toRational.val ≤ j.toRational.val from h) i.three_dvd
    (awayIndependentRationalStage p i) (awayIndependentRationalStage p j)).toRingHom) = _
  exact originalPrescribedDrinfeldTransition_spec ℚ _ _ _ _

@[reassoc] theorem awayIndependentRationalLimitProjection_compat
    {i j : AwayRationalDrinfeldIndex p} (h : i ≤ j) :
    awayIndependentRationalLimitProjection p j ≫ awayIndependentRationalTransition p h =
      awayIndependentRationalLimitProjection p i := by
  have hh := (awayIndependentRationalLimitCone p).w (homOfLE h).op
  change awayIndependentRationalLimitProjection p j ≫
    (awayIndependentRationalSchemeDiagram p).map (homOfLE h).op = _ at hh
  rwa [awayIndependentRationalSchemeDiagram_map] at hh

variable {X : Scheme}
def awayIndependentRationalConeOfLegs
    (f : ∀ i, X ⟶ Spec (.of (awayIndependentRationalStage p i).carrier))
    (hf : ∀ {i j} (h : i ≤ j), f j ≫ awayIndependentRationalTransition p h = f i) :
    Cone (awayIndependentRationalSchemeDiagram p) where
  pt := X
  π := {
    app := fun i => f i.unop
    naturality := by
      intro i j h
      change f j.unop = f i.unop ≫ (awayIndependentRationalSchemeDiagram p).map h
      have hh : h = (homOfLE (leOfHom h.unop)).op := Subsingleton.elim _ _
      rw [hh, awayIndependentRationalSchemeDiagram_map]
      exact (hf (leOfHom h.unop)).symm }

def awayIndependentRationalLimitLift
    (f : ∀ i, X ⟶ Spec (.of (awayIndependentRationalStage p i).carrier))
    (hf : ∀ {i j} (h : i ≤ j), f j ≫ awayIndependentRationalTransition p h = f i) :
    X ⟶ awayIndependentRationalLimitScheme p :=
  (awayIndependentRationalLimitCone_isLimit p).lift (awayIndependentRationalConeOfLegs p f hf)

@[reassoc] theorem awayIndependentRationalLimitLift_projection
    (f : ∀ i, X ⟶ Spec (.of (awayIndependentRationalStage p i).carrier))
    (hf : ∀ {i j} (h : i ≤ j), f j ≫ awayIndependentRationalTransition p h = f i)
    (i : AwayRationalDrinfeldIndex p) :
    awayIndependentRationalLimitLift p f hf ≫ awayIndependentRationalLimitProjection p i = f i :=
  (awayIndependentRationalLimitCone_isLimit p).fac (awayIndependentRationalConeOfLegs p f hf) (op i)

theorem awayIndependentRationalLimit_hom_ext
    {f g : X ⟶ awayIndependentRationalLimitScheme p}
    (h : ∀ i, f ≫ awayIndependentRationalLimitProjection p i =
      g ≫ awayIndependentRationalLimitProjection p i) : f = g :=
  (awayIndependentRationalLimitCone_isLimit p).hom_ext (fun i => h i.unop)
end VasiuICM
#print axioms VasiuICM.awayIndependentRationalLimitLift_projection
#print axioms VasiuICM.awayIndependentRationalLimit_hom_ext
