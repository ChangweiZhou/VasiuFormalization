import RequestProject.Vasiu.StandardModularDistinguishedCompatibleTower
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleAffine

/-! # The actual inverse limit of the prescribed-marking fibres

Each literal fibre is finite over the affine original coefficient base, hence
affine. The existing Spec-limit construction and the canonical affine
isomorphisms construct the limit of the already defined scheme diagram.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite

namespace VasiuICM.StandardModularDistinguishedCompatible
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The actual fibre diagram has a limit, obtained from its rings of global sections. -/
instance diagram_hasLimit : HasLimit (diagram R) := by
  haveI (i : (Level R)ᵒᵖ) : IsAffine ((diagram R).obj i) := fibre_affine R i.unop
  exact Aux.hasLimitOfAffineDiagram (diagram R)

#check diagram_hasLimit

/-- An actual scheme, constructed as the limit of the original prescribed-marking fibres. -/
def inverseLimit : Scheme := limit (diagram R)

def proj (i : Level R) : inverseLimit R ⟶ fibre R i :=
  limit.π (diagram R) (op i)

@[reassoc (attr := simp)] theorem proj_transition {i j : Level R} (hij : i ≤ j) :
    proj R j ≫ transition R hij = proj R i :=
  limit.w (diagram R) (homOfLE hij).op

#check proj_transition

/-- The arithmetic structure map is read at the original distinguished level three. -/
def limitStruct : inverseLimit R ⟶ Spec (CommRingCat.of (CoordinateRing R)) :=
  proj R (baseLevel R) ≫ struct R (baseLevel R)

@[reassoc (attr := simp)] theorem proj_struct (i : Level R) :
    proj R i ≫ struct R i = limitStruct R := by
  let hi : baseLevel R ≤ i := i.2
  calc
    proj R i ≫ struct R i =
        proj R i ≫ transition R hi ≫ struct R (baseLevel R) := by
      rw [transition_over]
    _ = proj R (baseLevel R) ≫ struct R (baseLevel R) := by
      rw [← Category.assoc, proj_transition]
    _ = limitStruct R := rfl

#check proj_struct

/-- Every compatible family of morphisms to the actual fibres has exactly one lift. -/
theorem inverseLimit_existsUnique_lift {Z : Scheme}
    (g : ∀ i : Level R, Z ⟶ fibre R i)
    (hg : ∀ {i j : Level R} (hij : i ≤ j), g j ≫ transition R hij = g i) :
    ∃! f : Z ⟶ inverseLimit R, ∀ i, f ≫ proj R i = g i := by
  let c : Cone (diagram R) :=
    { pt := Z
      π :=
        { app := fun i => g i.unop
          naturality := by
            intro i j h
            dsimp
            rw [Category.id_comp]
            exact (hg (leOfHom h.unop)).symm } }
  refine ⟨(limit.isLimit (diagram R)).lift c, ?_, ?_⟩
  · intro i
    exact (limit.isLimit (diagram R)).fac c (op i)
  · intro f hf
    apply (limit.isLimit (diagram R)).uniq c f
    intro i
    exact hf i.unop

#check inverseLimit_existsUnique_lift

end VasiuICM.StandardModularDistinguishedCompatible

