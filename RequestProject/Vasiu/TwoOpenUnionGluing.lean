import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! # Gluing on the union of two actual open immersions

This is a thin adapter for `Scheme.Cover.glueMorphisms`. Its domain is the
union of the two open images, and compatibility is transported from a supplied
actual pullback. It never assumes that the two opens cover the ambient scheme.
-/

noncomputable section

namespace VasiuICM.TwoOpenUnion

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {U V X P Y : Scheme.{u}}
variable (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]

/-- The union of the two actual open images in the ambient scheme. -/
def unionOpen : X.Opens := i.opensRange ⊔ j.opensRange

/-- The first open, factored through the union. -/
def inl : U ⟶ (unionOpen i j).toScheme :=
  IsOpenImmersion.lift (unionOpen i j).ι i (by
    rw [Scheme.Opens.range_ι]
    exact (show i.opensRange ≤ unionOpen i j from le_sup_left))

/-- The second open, factored through the union. -/
def inr : V ⟶ (unionOpen i j).toScheme :=
  IsOpenImmersion.lift (unionOpen i j).ι j (by
    rw [Scheme.Opens.range_ι]
    exact (show j.opensRange ≤ unionOpen i j from le_sup_right))

instance inl_isOpenImmersion : IsOpenImmersion (inl i j) := by
  dsimp only [inl]
  infer_instance

instance inr_isOpenImmersion : IsOpenImmersion (inr i j) := by
  dsimp only [inr]
  infer_instance

@[reassoc (attr := simp)]
theorem inl_ι : inl i j ≫ (unionOpen i j).ι = i :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem inr_ι : inr i j ≫ (unionOpen i j).ι = j :=
  IsOpenImmersion.lift_fac _ _ _

private def chart (U V : Scheme.{u}) : Bool → Scheme.{u}
  | false => U
  | true => V

private def chartInclusion : ∀ b, chart U V b ⟶ (unionOpen i j).toScheme
  | false => inl i j
  | true => inr i j

/-- The two given schemes cover precisely their union. -/
def cover : (unionOpen i j).toScheme.OpenCover where
  I₀ := Bool
  X := chart U V
  f := chartInclusion i j
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      rcases (show x.1 ∈ Set.range i ∪ Set.range j from x.2) with hi | hj
      · obtain ⟨u, hu⟩ := hi
        refine ⟨false, u, ?_⟩
        apply Subtype.ext
        simpa only [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] using!
          (congrArg (fun f : U ⟶ X => f u) (inl_ι i j)).trans hu
      · obtain ⟨v, hv⟩ := hj
        refine ⟨true, v, ?_⟩
        apply Subtype.ext
        simpa only [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] using!
          (congrArg (fun f : V ⟶ X => f v) (inr_ι i j)).trans hv
    · intro b
      cases b <;> dsimp only [chartInclusion] <;> infer_instance

private def chartMap (a : U ⟶ Y) (b : V ⟶ Y) : ∀ c, chart U V c ⟶ Y
  | false => a
  | true => b

variable {p : P ⟶ U} {q : P ⟶ V}
variable (h : IsPullback p q i j) (a : U ⟶ Y) (b : V ⟶ Y)
variable (hab : p ≫ a = q ≫ b)

include h hab

/-- Compatibility on the actual intersection implies compatibility after
any further restriction into both members of the pair. -/
theorem agreement {T : Scheme.{u}} (l : T ⟶ U) (r : T ⟶ V)
    (w : l ≫ i = r ≫ j) : l ≫ a = r ≫ b := by
  have hw := congrArg (fun f : P ⟶ Y => h.lift l r w ≫ f) hab
  simpa only [← Category.assoc, IsPullback.lift_fst, IsPullback.lift_snd] using! hw

private theorem chartMap_compatible :
    ∀ c d, pullback.fst ((cover i j).f c) ((cover i j).f d) ≫ chartMap a b c =
      pullback.snd _ _ ≫ chartMap a b d := by
  intro c d
  cases c <;> cases d
  · change pullback.fst (inl i j) (inl i j) ≫ a =
      pullback.snd (inl i j) (inl i j) ≫ a
    rw [fst_eq_snd_of_mono_eq]
  · change pullback.fst (inl i j) (inr i j) ≫ a =
      pullback.snd (inl i j) (inr i j) ≫ b
    apply agreement i j h a b hab
    simpa only [Category.assoc, inl_ι, inr_ι] using!
      congrArg (fun f => f ≫ (unionOpen i j).ι)
        (pullback.condition (f := inl i j) (g := inr i j))
  · change pullback.fst (inr i j) (inl i j) ≫ b =
      pullback.snd (inr i j) (inl i j) ≫ a
    symm
    apply agreement i j h a b hab
    simpa only [Category.assoc, inl_ι, inr_ι] using!
      congrArg (fun f => f ≫ (unionOpen i j).ι)
        (pullback.condition (f := inr i j) (g := inl i j)).symm
  · change pullback.fst (inr i j) (inr i j) ≫ b =
      pullback.snd (inr i j) (inr i j) ≫ b
    rw [fst_eq_snd_of_mono_eq]

/-- Glue compatible morphisms on the actual union of the two open domains. -/
def glue : (unionOpen i j).toScheme ⟶ Y :=
  (cover i j).glueMorphisms (chartMap a b) (chartMap_compatible i j h a b hab)

@[reassoc (attr := simp)]
theorem inl_glue : inl i j ≫ glue i j h a b hab = a :=
  (cover i j).ι_glueMorphisms (chartMap a b) (chartMap_compatible i j h a b hab) false

@[reassoc (attr := simp)]
theorem inr_glue : inr i j ≫ glue i j h a b hab = b :=
  (cover i j).ι_glueMorphisms (chartMap a b) (chartMap_compatible i j h a b hab) true

/-- The glued morphism is determined by its two restrictions. -/
theorem glue_unique (f : (unionOpen i j).toScheme ⟶ Y)
    (hf : inl i j ≫ f = a) (hg : inr i j ≫ f = b) :
    f = glue i j h a b hab := by
  apply (cover i j).hom_ext
  intro c
  cases c
  · change inl i j ≫ f = inl i j ≫ glue i j h a b hab
    rw [hf, inl_glue]
  · change inr i j ≫ f = inr i j ≫ glue i j h a b hab
    rw [hg, inr_glue]

/-- Gluing preserves the given structure morphism to the base. -/
theorem glue_over {B : Scheme.{u}} (s : Y ⟶ B) (t : X ⟶ B)
    (ha : a ≫ s = i ≫ t) (hb : b ≫ s = j ≫ t) :
    glue i j h a b hab ≫ s = (unionOpen i j).ι ≫ t := by
  apply (cover i j).hom_ext
  intro c
  cases c
  · change inl i j ≫ (glue i j h a b hab ≫ s) =
      inl i j ≫ ((unionOpen i j).ι ≫ t)
    simpa only [← Category.assoc, inl_glue, inl_ι] using! ha
  · change inr i j ≫ (glue i j h a b hab ≫ s) =
      inr i j ≫ ((unionOpen i j).ι ≫ t)
    simpa only [← Category.assoc, inr_glue, inr_ι] using! hb

end VasiuICM.TwoOpenUnion

#print axioms VasiuICM.TwoOpenUnion.cover
#print axioms VasiuICM.TwoOpenUnion.agreement
#print axioms VasiuICM.TwoOpenUnion.glue
#print axioms VasiuICM.TwoOpenUnion.inl_glue
#print axioms VasiuICM.TwoOpenUnion.inr_glue
#print axioms VasiuICM.TwoOpenUnion.glue_unique
#print axioms VasiuICM.TwoOpenUnion.glue_over
