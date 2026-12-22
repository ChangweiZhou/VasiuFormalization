import RequestProject.Vasiu.WeierstrassCubicGlobalAdditionCommutativity

/-! # The actual relative projective triple product

Both parenthesized addition morphisms below have the same genuine relative
triple product as source. This file constructs their maps and base compatibility;
it does not assert their equality.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

abbrev ProjectiveSquare := pullback (structureMorphism W) (structureMorphism W)

def projectiveSquareStructure : ProjectiveSquare W ⟶ Spec (CommRingCat.of A) :=
  pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W

abbrev ProjectiveTriple := pullback (projectiveSquareStructure W) (structureMorphism W)

def projectiveTriplePair12 : ProjectiveTriple W ⟶ ProjectiveSquare W :=
  pullback.fst (projectiveSquareStructure W) (structureMorphism W)

def projectiveTripleFirst : ProjectiveTriple W ⟶ projectiveScheme W :=
  projectiveTriplePair12 W ≫ pullback.fst (structureMorphism W) (structureMorphism W)

def projectiveTripleSecond : ProjectiveTriple W ⟶ projectiveScheme W :=
  projectiveTriplePair12 W ≫ pullback.snd (structureMorphism W) (structureMorphism W)

def projectiveTripleThird : ProjectiveTriple W ⟶ projectiveScheme W :=
  pullback.snd (projectiveSquareStructure W) (structureMorphism W)

theorem projectiveTripleFirst_over_second :
    projectiveTripleFirst W ≫ structureMorphism W =
      projectiveTripleSecond W ≫ structureMorphism W := by
  exact Category.assoc _ _ _ |>.trans
    ((congrArg (fun f => projectiveTriplePair12 W ≫ f) pullback.condition).trans
      (Category.assoc _ _ _).symm)

theorem projectiveTripleFirst_over_third :
    projectiveTripleFirst W ≫ structureMorphism W =
      projectiveTripleThird W ≫ structureMorphism W := by
  rw [projectiveTripleFirst, Category.assoc]
  exact pullback.condition

def projectiveTriplePair23 : ProjectiveTriple W ⟶ ProjectiveSquare W :=
  pullback.lift (projectiveTripleSecond W) (projectiveTripleThird W)
    ((projectiveTripleFirst_over_second W).symm.trans (projectiveTripleFirst_over_third W))

@[reassoc (attr := simp)] theorem projectiveTriplePair23_fst :
    projectiveTriplePair23 W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      projectiveTripleSecond W := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem projectiveTriplePair23_snd :
    projectiveTriplePair23 W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      projectiveTripleThird W := pullback.lift_snd _ _ _

theorem projectiveTriple_hom_ext {T : Scheme.{u}} {f g : T ⟶ ProjectiveTriple W}
    (h₁ : f ≫ projectiveTripleFirst W = g ≫ projectiveTripleFirst W)
    (h₂ : f ≫ projectiveTripleSecond W = g ≫ projectiveTripleSecond W)
    (h₃ : f ≫ projectiveTripleThird W = g ≫ projectiveTripleThird W) : f = g := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [projectiveTripleFirst, projectiveTriplePair12, Category.assoc] using! h₁
    · simpa only [projectiveTripleSecond, projectiveTriplePair12, Category.assoc] using! h₂
  · exact h₃

/-- The cyclic rotation `(P,Q,R) ↦ (R,P,Q)` on the actual triple product. -/
def projectiveTripleRotate : ProjectiveTriple W ⟶ ProjectiveTriple W :=
  pullback.lift
    (pullback.lift (projectiveTripleThird W) (projectiveTripleFirst W)
      (projectiveTripleFirst_over_third W).symm)
    (projectiveTripleSecond W) (by
      simp only [projectiveSquareStructure, pullback.lift_fst_assoc]
      exact (projectiveTripleFirst_over_third W).symm.trans
        (projectiveTripleFirst_over_second W))

@[reassoc (attr := simp)] theorem projectiveTripleRotate_first :
    projectiveTripleRotate W ≫ projectiveTripleFirst W = projectiveTripleThird W := by
  simp only [projectiveTripleRotate, projectiveTripleFirst, projectiveTriplePair12,
    pullback.lift_fst_assoc, pullback.lift_fst]

@[reassoc (attr := simp)] theorem projectiveTripleRotate_second :
    projectiveTripleRotate W ≫ projectiveTripleSecond W = projectiveTripleFirst W := by
  simp only [projectiveTripleRotate, projectiveTripleSecond, projectiveTriplePair12,
    pullback.lift_fst_assoc, pullback.lift_snd]

@[reassoc (attr := simp)] theorem projectiveTripleRotate_third :
    projectiveTripleRotate W ≫ projectiveTripleThird W = projectiveTripleSecond W :=
  pullback.lift_snd _ _ _

theorem projectiveTripleRotate_cube :
    projectiveTripleRotate W ≫ projectiveTripleRotate W ≫ projectiveTripleRotate W = 𝟙 _ := by
  apply projectiveTriple_hom_ext <;> simp only [Category.assoc, Category.id_comp,
    projectiveTripleRotate_first, projectiveTripleRotate_second, projectiveTripleRotate_third]

def projectiveTripleRotateIso : ProjectiveTriple W ≅ ProjectiveTriple W where
  hom := projectiveTripleRotate W
  inv := projectiveTripleRotate W ≫ projectiveTripleRotate W
  hom_inv_id := projectiveTripleRotate_cube W
  inv_hom_id := by rw [Category.assoc]; exact projectiveTripleRotate_cube W

instance projectiveTripleRotate_isIso : IsIso (projectiveTripleRotate W) :=
  inferInstanceAs (IsIso (projectiveTripleRotateIso W).hom)

@[reassoc] theorem projectiveTripleRotate_pair23 :
    projectiveTripleRotate W ≫ projectiveTriplePair23 W = projectiveTriplePair12 W := by
  apply pullback.hom_ext
  · simp only [Category.assoc, projectiveTriplePair23_fst, projectiveTripleRotate_second]
    rfl
  · simp only [Category.assoc, projectiveTriplePair23_snd, projectiveTripleRotate_third]
    rfl

variable [W.IsElliptic]

/-- The actual ordered pair `(P+Q,R)`. -/
def projectiveTripleLeftPair : ProjectiveTriple W ⟶ ProjectiveSquare W :=
  pullback.lift (projectiveTriplePair12 W ≫ projectiveAddition W)
    (projectiveTripleThird W) (by
      rw [Category.assoc, projectiveAddition_over]
      exact pullback.condition)

/-- The actual ordered pair `(P,Q+R)`. -/
def projectiveTripleRightPair : ProjectiveTriple W ⟶ ProjectiveSquare W :=
  pullback.lift (projectiveTripleFirst W)
    (projectiveTriplePair23 W ≫ projectiveAddition W) (by
      rw [Category.assoc, projectiveAddition_over,
        ← Category.assoc, projectiveTriplePair23_fst]
      exact projectiveTripleFirst_over_second W)

@[reassoc (attr := simp)] theorem projectiveTripleLeftPair_fst :
    projectiveTripleLeftPair W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      projectiveTriplePair12 W ≫ projectiveAddition W := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem projectiveTripleLeftPair_snd :
    projectiveTripleLeftPair W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      projectiveTripleThird W := pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem projectiveTripleRightPair_fst :
    projectiveTripleRightPair W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      projectiveTripleFirst W := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem projectiveTripleRightPair_snd :
    projectiveTripleRightPair W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      projectiveTriplePair23 W ≫ projectiveAddition W := pullback.lift_snd _ _ _

/-- `(P+Q)+R`, as a morphism on the original relative triple product. -/
def projectiveAdditionLeftAssociated : ProjectiveTriple W ⟶ projectiveScheme W :=
  projectiveTripleLeftPair W ≫ projectiveAddition W

/-- `P+(Q+R)`, as a morphism on the original relative triple product. -/
def projectiveAdditionRightAssociated : ProjectiveTriple W ⟶ projectiveScheme W :=
  projectiveTripleRightPair W ≫ projectiveAddition W

@[reassoc] theorem projectiveAdditionLeftAssociated_over :
    projectiveAdditionLeftAssociated W ≫ structureMorphism W =
      projectiveTripleFirst W ≫ structureMorphism W := by
  simp only [projectiveAdditionLeftAssociated, Category.assoc, projectiveAddition_over,
    projectiveTripleLeftPair_fst_assoc, projectiveTripleFirst]

@[reassoc] theorem projectiveAdditionRightAssociated_over :
    projectiveAdditionRightAssociated W ≫ structureMorphism W =
      projectiveTripleFirst W ≫ structureMorphism W := by
  simp only [projectiveAdditionRightAssociated, Category.assoc, projectiveAddition_over,
    projectiveTripleRightPair_fst_assoc]

@[reassoc] theorem projectiveTripleRotate_rightPair :
    projectiveTripleRotate W ≫ projectiveTripleRightPair W =
      projectiveTripleLeftPair W ≫ projectivePairSwap W := by
  apply pullback.hom_ext
  · simp only [Category.assoc, projectiveTripleRightPair_fst, projectiveTripleRotate_first,
      projectivePairSwap, pullbackSymmetry_hom_comp_fst, projectiveTripleLeftPair_snd]
  · simp only [Category.assoc, projectiveTripleRightPair_snd,
      projectiveTripleRotate_pair23_assoc, projectivePairSwap,
      pullbackSymmetry_hom_comp_snd, projectiveTripleLeftPair_fst]

@[reassoc] theorem projectiveTripleRotate_rightAssociated :
    projectiveTripleRotate W ≫ projectiveAdditionRightAssociated W =
      projectiveAdditionLeftAssociated W := by
  rw [projectiveAdditionRightAssociated, ← Category.assoc,
    projectiveTripleRotate_rightPair, Category.assoc, projectivePairSwap_addition]
  rfl

end VasiuICM.WeierstrassCubic
