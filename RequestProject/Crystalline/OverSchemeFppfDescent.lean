import RequestProject.Verified.FppfMorphismDescent
import RequestProject.Crystalline.OverSchemeDescent

/-!
# fppf covers inside `Over S`, and descent of morphisms along them

`RequestProject/Crystalline/OverSchemeDescent.lean` provides `VasiuICM.IsOverCover`
(affine + flat + surjective) and descent of morphisms along such covers.  The
projection `E → A` of a Messing vector extension is **not** known to be affine; it is
flat, surjective and locally of finite presentation.  This file therefore repeats the
`Over S` bridge for the fppf case, on top of
`VasiuICM.FpqcDescent.exists_descent_of_fppf`.

* `VasiuICM.IsOverCoverFppf c` — a morphism of `Over S` whose underlying morphism of
  schemes is flat, surjective and locally of finite presentation;
* `VasiuICM.IsOverCoverFppf.epi`, `eq_of_comp_eq` — such a morphism is an epimorphism
  of `Over S`;
* `VasiuICM.IsOverCoverFppf.descend` — descent of morphisms of `Over S` along it, in
  the functor-of-points form.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace VasiuICM

variable {S : Scheme.{u}}

/-- **An fppf cover inside `Over S`**: a morphism of `S`-schemes whose underlying
morphism of schemes is flat, surjective and locally of finite presentation.  This is
exactly the exactness condition carried by the projection of a Messing vector
extension. -/
structure IsOverCoverFppf {W Y : Over S} (c : W ⟶ Y) : Prop where
  /-- The underlying morphism of schemes is flat. -/
  flat : Flat c.left
  /-- The underlying morphism of schemes is surjective. -/
  surjective : Surjective c.left
  /-- The underlying morphism of schemes is locally of finite presentation. -/
  locallyOfFinitePresentation : LocallyOfFinitePresentation c.left

namespace IsOverCoverFppf

variable {W Y T : Over S} {c : W ⟶ Y}

/-- An affine fpqc cover is in particular an fppf cover as soon as it is locally of
finite presentation. -/
theorem of_isOverCover (hc : IsOverCover c) (h : LocallyOfFinitePresentation c.left) :
    IsOverCoverFppf c :=
  ⟨hc.flat, hc.surjective, h⟩

/-- An fppf cover is an epimorphism of `Over S` (Stacks 02VW). -/
theorem epi (hc : IsOverCoverFppf c) : Epi c := by
  haveI := hc.flat
  haveI := hc.surjective
  refine ⟨fun {T} f₁ f₂ h => ?_⟩
  apply Over.OverMorphism.ext
  refine VasiuICM.FpqcDescent.eq_of_comp_eq c.left ?_
  exact congrArg CommaMorphism.left h

/-- Cancellation along an fppf cover. -/
theorem eq_of_comp_eq (hc : IsOverCoverFppf c) {f₁ f₂ : Y ⟶ T} (h : c ≫ f₁ = c ≫ f₂) :
    f₁ = f₂ := by
  haveI := hc.epi
  exact (cancel_epi c).mp h

/-- **Descent of morphisms of `S`-schemes along an fppf cover.**

If `g : W ⟶ T` takes equal values on any two points of `W` with the same image in `Y`
— the functor-of-points form of the cocycle condition — then `g` factors uniquely
through the cover.  Proved from
`VasiuICM.FpqcDescent.exists_descent_of_fppf`. -/
theorem descend (hc : IsOverCoverFppf c) (g : W ⟶ T)
    (hg : ∀ {Z : Over S} (p₁ p₂ : Z ⟶ W), p₁ ≫ c = p₂ ≫ c → p₁ ≫ g = p₂ ≫ g) :
    ∃! f : Y ⟶ T, c ≫ f = g := by
  haveI := hc.flat
  haveI := hc.surjective
  haveI := hc.locallyOfFinitePresentation
  have hW : c.left ≫ Y.hom = W.hom := Over.w c
  obtain ⟨f₀, hf₀, -⟩ :=
    VasiuICM.FpqcDescent.exists_descent_of_fppf c.left g.left (by
      intro T' p₁ p₂ h
      have h₂ : p₂ ≫ W.hom = p₁ ≫ W.hom := by
        rw [← hW, ← Category.assoc, ← h, Category.assoc]
      set P₁ : Over.mk (p₁ ≫ W.hom) ⟶ W := Over.homMk p₁ rfl with hP₁
      set P₂ : Over.mk (p₁ ≫ W.hom) ⟶ W := Over.homMk p₂ h₂ with hP₂
      have hP : P₁ ≫ c = P₂ ≫ c := by
        apply Over.OverMorphism.ext
        simpa [hP₁, hP₂] using! h
      have := hg P₁ P₂ hP
      simpa [hP₁, hP₂] using! congrArg CommaMorphism.left this)
  have hover : f₀ ≫ T.hom = Y.hom := by
    refine VasiuICM.FpqcDescent.eq_of_comp_eq c.left ?_
    rw [← Category.assoc, hf₀, Over.w g, ← hW]
  refine ⟨Over.homMk f₀ hover, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    simpa using! hf₀
  · intro f' hf'
    refine hc.eq_of_comp_eq (hf'.trans ?_)
    apply Over.OverMorphism.ext
    simpa using! hf₀.symm

/-- **Base change of an fppf cover.**

For any morphism `h : Z ⟶ Y` there is an actual fppf cover `c' : Z' ⟶ Z` — the actual
fibre product `Z ×_Y W` — together with an actual lift `l : Z' ⟶ W` of `h` along `c`.
This is what makes it possible to *construct* points of `Y` locally: every point of `Y`
lifts to `W` after an actual fppf base change. -/
theorem baseChange {W Y Z : Over S} {c : W ⟶ Y} (hc : IsOverCoverFppf c) (h : Z ⟶ Y) :
    ∃ (Z' : Over S) (c' : Z' ⟶ Z) (l : Z' ⟶ W), IsOverCoverFppf c' ∧ l ≫ c = c' ≫ h := by
  haveI := hc.flat; haveI := hc.surjective; haveI := hc.locallyOfFinitePresentation
  set p₁ := pullback.fst h.left c.left with hp₁
  set p₂ := pullback.snd h.left c.left with hp₂
  have hcond : p₁ ≫ h.left = p₂ ≫ c.left := pullback.condition
  have hl : p₂ ≫ W.hom = p₁ ≫ Z.hom := by
    rw [← Over.w c, ← Category.assoc, ← hcond, Category.assoc, Over.w h]
  refine ⟨Over.mk (p₁ ≫ Z.hom), Over.homMk p₁ rfl, Over.homMk p₂ hl, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact MorphismProperty.pullback_fst (P := @Flat) _ _ hc.flat
  · exact MorphismProperty.pullback_fst (P := @Surjective) _ _ hc.surjective
  · exact MorphismProperty.pullback_fst (P := @LocallyOfFinitePresentation) _ _
      hc.locallyOfFinitePresentation
  · apply Over.OverMorphism.ext
    simpa using! hcond.symm

/-- fppf covers are stable under composition. -/
theorem comp {W Y Z : Over S} {c : W ⟶ Y} {d : Y ⟶ Z} (hc : IsOverCoverFppf c)
    (hd : IsOverCoverFppf d) : IsOverCoverFppf (c ≫ d) := by
  haveI := hc.flat; haveI := hc.surjective; haveI := hc.locallyOfFinitePresentation
  haveI := hd.flat; haveI := hd.surjective; haveI := hd.locallyOfFinitePresentation
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [Over.comp_left]; infer_instance

end IsOverCoverFppf

end VasiuICM

end
