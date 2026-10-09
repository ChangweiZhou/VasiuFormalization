import RequestProject.Concrete.LevelModuliTower
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Fiber

/-!
# Surjectivity and nonemptiness of the actual affine tower limit

The limit here is the existing `Spec (colim_i B₀ i)`. Surjective affine
transitions imply that each of its projections is surjective: over a point
of a fixed level, the cofinal diagram of scheme-theoretic fibers consists
of nonempty affine schemes, so its limit is nonempty by Mathlib's
`Scheme.nonempty_of_isLimit`.

Finite étaleness is stronger than the hypotheses needed for this consequence.
No nonemptiness of a finite level or of the arithmetic base is postulated.
-/

noncomputable section

universe u

namespace VasiuICM.LevelModuli

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] IsCofiltered.isConnected

/-- A limit of a cofiltered diagram with affine surjective transition maps
surjects onto each member. The proof applies the existing nonemptiness theorem
to the residue-field fibers over the cofinal category `Over i`. -/
theorem surjective_limitProjection_of_affine_surjective
    {I : Type u} [Category.{u} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ {i j} (f : i ⟶ j), Surjective (D.map f)] (i : I) :
    Function.Surjective (c.π.app i) := by
  intro x
  let F : Over i ⥤ Scheme :=
    Over.post D ⋙ Over.pullback ((D.obj i).fromSpecResidueField x) ⋙ Over.forget _
  let c' : Cone F :=
    (Over.pullback ((D.obj i).fromSpecResidueField x) ⋙ Over.forget _).mapCone
      ((Over.conePost D i).obj c)
  let hc' : IsLimit c' :=
    isLimitOfPreserves
      (Over.pullback ((D.obj i).fromSpecResidueField x) ⋙ Over.forget _)
      (Over.isLimitConePost i hc)
  haveI (j : Over i) : IsAffine (F.obj j) := by
    change IsAffine ((D.map j.hom).fiber x)
    infer_instance
  haveI {j k : Over i} (f : j ⟶ k) : IsAffineHom (F.map f) := inferInstance
  haveI (j : Over i) : Nonempty (F.obj j) := by
    change Nonempty ((D.map j.hom).fiber x)
    obtain ⟨y, hy⟩ := (D.map j.hom).surjective x
    exact ⟨((D.map j.hom).fiberHomeo x).symm ⟨y, hy⟩⟩
  haveI (j : Over i) : CompactSpace (F.obj j) := inferInstance
  have hne : Nonempty ((c.π.app i).fiber x) :=
    Scheme.nonempty_of_isLimit F c' hc'
  obtain ⟨y⟩ := hne
  exact ⟨(c.π.app i).fiberι x y, ((c.π.app i).fiberHomeo x y).property⟩

namespace PrincipalLevelTower

variable {A : Type u} [CommRing A] (T : PrincipalLevelTower A)
  [IsDirected T.Index (· ≤ ·)]

/-- Every projection from the existing ring-colimit model is surjective when
the actual level-forgetting transitions are surjective. -/
theorem proj_surjective
    (htrans : ∀ {i j : T.Index} (h : i ≤ j), Function.Surjective (T.transition h))
    (i : T.Index) : Function.Surjective (T.proj i) := by
  let D := T.ringDiagram.op ⋙ Scheme.Spec
  haveI {j k : T.Indexᵒᵖ} (f : j ⟶ k) : IsAffineHom (D.map f) := by
    change IsAffineHom (Spec.map (T.ringMap (leOfHom f.unop)))
    infer_instance
  haveI {j k : T.Indexᵒᵖ} (f : j ⟶ k) : Surjective (D.map f) :=
    ⟨htrans (leOfHom f.unop)⟩
  exact surjective_limitProjection_of_affine_surjective D T.limitCone
    T.limitConeIsLimit (Opposite.op i)

/-- Nonempty finite levels imply that the actual inverse limit is nonempty.
No transition-surjectivity assumption is needed for this weaker consequence. -/
theorem limitModel_nonempty [∀ i : T.Index, Nonempty (T.obj i)] :
    Nonempty T.limitModel := by
  let D := T.ringDiagram.op ⋙ Scheme.Spec
  haveI (i : T.Indexᵒᵖ) : IsAffine (D.obj i) := inferInstanceAs (IsAffine (Spec _))
  haveI {i j : T.Indexᵒᵖ} (f : i ⟶ j) : IsAffineHom (D.map f) := inferInstance
  haveI (i : T.Indexᵒᵖ) : Nonempty (D.obj i) := inferInstanceAs (Nonempty (T.obj i.unop))
  haveI (i : T.Indexᵒᵖ) : CompactSpace (D.obj i) := inferInstance
  exact Scheme.nonempty_of_isLimit D T.limitCone T.limitConeIsLimit

/-- One nonempty level suffices when all level transitions are surjective. -/
theorem limitModel_nonempty_of_surjective
    (htrans : ∀ {i j : T.Index} (h : i ≤ j), Function.Surjective (T.transition h))
    (i : T.Index) [Nonempty (T.obj i)] : Nonempty T.limitModel := by
  obtain ⟨x⟩ := inferInstanceAs (Nonempty (T.obj i))
  obtain ⟨y, _⟩ := T.proj_surjective htrans i x
  exact ⟨y⟩

/-- Surjectivity of the original finite-level structure maps passes to the
existing limit structure map when the directed index is nonempty. -/
theorem limitStruct_surjective [Nonempty T.Index]
    (htrans : ∀ {i j : T.Index} (h : i ≤ j), Function.Surjective (T.transition h))
    (hstruct : ∀ i : T.Index, Function.Surjective (T.structMor i)) :
    Function.Surjective T.limitStruct :=
  (hstruct T.baseIndex).comp (T.proj_surjective htrans T.baseIndex)

end PrincipalLevelTower
end VasiuICM.LevelModuli
