import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-! Actual directed-tail affine charts of scheme inverse limits. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace VasiuICM.RelativeNormalizationAffineTransitionLimit
universe u

section Tail

variable {ι : Type u} [Preorder ι]

/-- The actual directed tail above a fixed finite level. -/
def Tail (i : ι) := {j : ι // i ≤ j}

instance (i : ι) : Preorder (Tail i) := inferInstanceAs (Preorder {j : ι // i ≤ j})
instance (i : ι) : Nonempty (Tail i) := ⟨⟨i, le_rfl⟩⟩

instance [IsDirectedOrder ι] (i : ι) : IsDirectedOrder (Tail i) where
  directed j k := by
    obtain ⟨l, hj, hk⟩ := exists_ge_ge j.1 k.1
    exact ⟨⟨l, j.2.trans hj⟩, hj, hk⟩

/-- A finer level is an object over the selected level in the inverse
index category. -/
def tailToOver (i : ι) : (Tail i)ᵒᵖ ⥤ Over (Opposite.op i) where
  obj j := Over.mk (homOfLE j.unop.2).op
  map {j k} f := Over.homMk
    (homOfLE (show k.unop.1 ≤ j.unop.1 from leOfHom f.unop)).op
    (Subsingleton.elim _ _)
  map_id _ := by ext <;> apply Subsingleton.elim
  map_comp _ _ := by ext <;> apply Subsingleton.elim

/-- Conversely, an object over the selected level is precisely a finer
level, because the original index category is a preorder. -/
def overToTail (i : ι) : Over (Opposite.op i) ⥤ (Tail i)ᵒᵖ where
  obj j := Opposite.op ⟨j.left.unop, leOfHom j.hom.unop⟩
  map f := (homOfLE (leOfHom f.left.unop)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The tail reindexing is an actual categorical equivalence, not an
extra cofinality assumption. -/
def tailEquivalence (i : ι) : (Tail i)ᵒᵖ ≌ Over (Opposite.op i) where
  functor := tailToOver i
  inverse := overToTail i
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun _ => Over.isoMk (Iso.refl _) (Subsingleton.elim _ _))
    (fun _ => by ext <;> apply Subsingleton.elim)
  functor_unitIso_comp _ := by ext <;> apply Subsingleton.elim

instance tailToOver_isEquivalence (i : ι) : (tailToOver i).IsEquivalence :=
  (tailEquivalence i).isEquivalence_functor

end Tail

section OpenDiagrams

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (D : ιᵒᵖ ⥤ Scheme.{u}) (c : Cone D)
  (i : ι) (U : (D.obj (Opposite.op i)).Opens)

/-- The genuine inverse images of one finite-stage open, indexed by the
directed tail. -/
def tailOpensDiagram : (Tail i)ᵒᵖ ⥤ Scheme.{u} :=
  tailToOver i ⋙ opensDiagram D (Opposite.op i) U

/-- Its vertex is the genuine inverse image open of the given cone point. -/
def tailOpensCone : Cone (tailOpensDiagram D i U) :=
  (opensCone D c (Opposite.op i) U).whisker (tailToOver i)

/-- Restricting the actual scheme limit to this open commutes with the
actual tail diagram. -/
def isLimitTailOpensCone (hc : IsLimit c) : IsLimit (tailOpensCone D c i U) :=
  (Functor.Initial.isLimitWhiskerEquiv (tailToOver i)
    (opensCone D c (Opposite.op i) U)).symm
    (isLimitOpensCone D c hc (Opposite.op i) U)

/-- Every restricted transition is the actual base change of the original
transition along the target open immersion. -/
theorem isPullback_opensDiagram_map {j k : Over (Opposite.op i)} (f : j ⟶ k) :
    IsPullback ((opensDiagram D (Opposite.op i) U).map f)
      ((opensDiagramι D (Opposite.op i) U).app j)
      ((opensDiagramι D (Opposite.op i) U).app k) (D.map f.left) := by
  apply IsOpenImmersion.isPullback
  · simp [opensDiagram, opensDiagramι]
  · dsimp only [opensDiagramι]
    simp only [Scheme.Opens.opensRange_ι]
    rw [← Scheme.Hom.comp_preimage, ← D.map_comp, Over.w f]

variable [∀ {j k} (f : j ⟶ k), IsAffineHom (D.map f)]

/-- Affineness of every chart stage comes from the transition's actual
affineness, without an affine hypothesis on the original stages. -/
theorem isAffine_tailOpensDiagram_obj (hU : IsAffineOpen U) (j : (Tail i)ᵒᵖ) :
    IsAffine ((tailOpensDiagram D i U).obj j) :=
  hU.preimage (D.map ((tailToOver i).obj j).hom)

end OpenDiagrams

end VasiuICM.RelativeNormalizationAffineTransitionLimit

#print axioms VasiuICM.RelativeNormalizationAffineTransitionLimit.tailEquivalence
#print axioms VasiuICM.RelativeNormalizationAffineTransitionLimit.isLimitTailOpensCone
#print axioms VasiuICM.RelativeNormalizationAffineTransitionLimit.isPullback_opensDiagram_map
