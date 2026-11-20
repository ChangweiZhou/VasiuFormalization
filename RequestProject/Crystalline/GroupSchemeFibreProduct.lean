import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import RequestProject.Crystalline.FibreProductGroupObject
import RequestProject.Crystalline.GroupSchemeOver

/-!
# The fibre product of commutative group schemes

Given two homomorphisms of commutative group schemes over `S`

```text
f : B ⟶ A,   g : E ⟶ A
```

this module constructs the **actual fibre product `B ×_A E`** as an actual
commutative group scheme over `S`: the carrier is the actual scheme-theoretic
fibre product `Limits.pullback f.left g.left`, and the group structure is the
actual group-object structure obtained from the functor-of-points description

```text
T ↦ {(b, e) ∈ (T ⟶ B) × (T ⟶ E) | f ∘ b = g ∘ e}
```

through `RequestProject/Crystalline/FibreProductGroupObject.lean`.  No group law
is postulated: multiplication, unit and inverse are actual morphisms of schemes
produced by representability, exactly as for the torsion schemes of
`RequestProject/Crystalline/TorsionScheme.lean`.

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: the pullback `f^*X` of an extension of commutative
  group schemes along a homomorphism `f : B → A` of the base group scheme; its
  total space is the fibre product `B ×_A E`.
* W. Messing, *The crystals associated to Barsotti–Tate groups, with applications
  to abelian schemes*, LNM 264, Ch. I: the projection `E → A` of a vector
  extension is an fppf `K`-torsor, and torsors are trivialised by pulling back
  along themselves; the fibre product used there is the one built here.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2 (the universal vector extension of an
  abelian scheme) is the consumer of this construction.

## Main declarations

* `VasiuICM.CommGroupSchemeOver.fibProdCarrier` — the actual scheme `B ×_A E`.
* `VasiuICM.CommGroupSchemeOver.fibProdRepresentableBy` — it represents the
  fibre-product presheaf of groups.
* `VasiuICM.CommGroupSchemeOver.fibProd` — the actual commutative group scheme
  `B ×_A E` over `S`.
* `VasiuICM.CommGroupSchemeOver.fibProdFst`, `fibProdSnd` — the two projections,
  actual homomorphisms of group schemes.
* `VasiuICM.CommGroupSchemeOver.fibProdLift` — the actual universal property, in
  the functor-of-points form, together with `fibProdLift_isMonHom`.
* `VasiuICM.CommGroupSchemeOver.flat_fibProdFst`, `surjective_fibProdFst`,
  `lfp_fibProdFst` — the first projection inherits flatness, surjectivity and
  local finite presentation from `g`, because it is its base change.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace VasiuICM
namespace CommGroupSchemeOver

variable {S : Scheme.{u}} {A B E : CommGroupSchemeOver S}

section FibProd

variable (f : B.overObj ⟶ A.overObj) (g : E.overObj ⟶ A.overObj)

/-- **The carrier of the fibre product `B ×_A E`**: the actual scheme-theoretic
fibre product of the two underlying morphisms of schemes. -/
def fibProdCarrier : Scheme.{u} := Limits.pullback f.left g.left

/-- The structure morphism of `B ×_A E` over `S`, through the first factor. -/
def fibProdStruct : fibProdCarrier f g ⟶ S := pullback.fst f.left g.left ≫ B.hom

/-- `B ×_A E`, as an object of the category of `S`-schemes. -/
def fibProdOver : Over S := Over.mk (fibProdStruct f g)

@[simp] lemma fibProdOver_left : (fibProdOver f g).left = fibProdCarrier f g := rfl

@[simp] lemma fibProdOver_hom : (fibProdOver f g).hom = fibProdStruct f g := rfl

/-- The first projection `B ×_A E ⟶ B`, as a morphism of `S`-schemes. -/
def fibProdFst : fibProdOver f g ⟶ B.overObj :=
  Over.homMk (pullback.fst f.left g.left) rfl

/-- The second projection `B ×_A E ⟶ E`, as a morphism of `S`-schemes. -/
def fibProdSnd : fibProdOver f g ⟶ E.overObj :=
  Over.homMk (pullback.snd f.left g.left) (by
    have hg : g.left ≫ A.hom = E.hom := Over.w g
    have hf : f.left ≫ A.hom = B.hom := Over.w f
    show pullback.snd f.left g.left ≫ E.hom = pullback.fst f.left g.left ≫ B.hom
    rw [← hg, ← hf, ← Category.assoc, ← Category.assoc, pullback.condition])

@[simp] lemma fibProdFst_left : (fibProdFst f g).left = pullback.fst f.left g.left := rfl

@[simp] lemma fibProdSnd_left : (fibProdSnd f g).left = pullback.snd f.left g.left := rfl

/-- The defining equation of the fibre product, in `Over S`. -/
lemma fibProdFst_comp_base : fibProdFst f g ≫ f = fibProdSnd f g ≫ g := by
  apply Over.OverMorphism.ext
  exact pullback.condition

/-- **The universal property of `B ×_A E`**: a pair of `S`-morphisms with equal
composites into `A` lifts to the fibre product. -/
def fibProdLift {Y : Over S} (b : Y ⟶ B.overObj) (e : Y ⟶ E.overObj)
    (h : b ≫ f = e ≫ g) : Y ⟶ fibProdOver f g :=
  Over.homMk (pullback.lift b.left e.left (congrArg CommaMorphism.left h))
    (by
      show pullback.lift b.left e.left _ ≫ pullback.fst f.left g.left ≫ B.hom = Y.hom
      rw [← Category.assoc, pullback.lift_fst]
      exact Over.w b)

@[simp] lemma fibProdLift_comp_fst {Y : Over S} (b : Y ⟶ B.overObj) (e : Y ⟶ E.overObj)
    (h : b ≫ f = e ≫ g) : fibProdLift f g b e h ≫ fibProdFst f g = b := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

@[simp] lemma fibProdLift_comp_snd {Y : Over S} (b : Y ⟶ B.overObj) (e : Y ⟶ E.overObj)
    (h : b ≫ f = e ≫ g) : fibProdLift f g b e h ≫ fibProdSnd f g = e := by
  apply Over.OverMorphism.ext
  exact pullback.lift_snd _ _ _

section Group

variable [IsMonHom f] [IsMonHom g]

/-- **`B ×_A E` represents the fibre-product presheaf of groups.** -/
def fibProdRepresentableBy :
    (fibProdFunctor f g ⋙ forget _).RepresentableBy (fibProdOver f g) where
  homEquiv {Y} :=
    { toFun h := ⟨(h ≫ fibProdFst f g, h ≫ fibProdSnd f g), by
        show (h ≫ fibProdFst f g) ≫ f = (h ≫ fibProdSnd f g) ≫ g
        rw [Category.assoc, Category.assoc, fibProdFst_comp_base]⟩
      invFun a := fibProdLift f g a.1.1 a.1.2 a.2
      left_inv h := by
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · exact pullback.lift_fst _ _ _
        · exact pullback.lift_snd _ _ _
      right_inv a := by
        apply Subtype.ext
        exact Prod.ext (fibProdLift_comp_fst f g _ _ a.2) (fibProdLift_comp_snd f g _ _ a.2) }
  homEquiv_comp {Y Z} u h := by
    apply Subtype.ext
    exact Prod.ext (Category.assoc u h (fibProdFst f g)).symm
      (Category.assoc u h (fibProdSnd f g)).symm

/-- **The actual group-object structure on `B ×_A E`** in the category of
`S`-schemes. -/
instance fibProdGrpObj : GrpObj (fibProdOver f g) :=
  grpObjOfFibProdRepresentableBy _ (fibProdRepresentableBy f g)

/-- The group structure of `B ×_A E` is commutative. -/
instance fibProdIsCommMonObj : IsCommMonObj (fibProdOver f g) :=
  isCommMonObj_of_fibProd_representableBy _ (fibProdRepresentableBy f g)

/-- **The actual fibre product `B ×_A E` of commutative group schemes.** -/
def fibProd : CommGroupSchemeOver S := ofOverComm (fibProdOver f g)

@[simp] lemma fibProd_carrier : (fibProd f g).carrier = Limits.pullback f.left g.left := rfl

@[simp] lemma fibProd_hom : (fibProd f g).hom = fibProdStruct f g := rfl

/-- The carrier of the fibre product, viewed in `Over S`, is the object used in
the representability statement. -/
lemma fibProd_overObj : (fibProd f g).overObj = fibProdOver f g := rfl

/-- **The first projection is a homomorphism of group schemes.** -/
instance isMonHom_fibProdFst : IsMonHom (fibProdFst f g) :=
  isMonHom_fst_of_fibProd_representableBy _ (fibProdRepresentableBy f g) _ (fun _ => rfl)

/-- **The second projection is a homomorphism of group schemes.** -/
instance isMonHom_fibProdSnd : IsMonHom (fibProdSnd f g) :=
  isMonHom_snd_of_fibProd_representableBy _ (fibProdRepresentableBy f g) _ (fun _ => rfl)

/-- **A morphism into the fibre product is determined by its components.** -/
lemma fibProd_hom_ext' {Y : Over S} {a b : Y ⟶ fibProdOver f g}
    (h₁ : a ≫ fibProdFst f g = b ≫ fibProdFst f g)
    (h₂ : a ≫ fibProdSnd f g = b ≫ fibProdSnd f g) : a = b :=
  fibProd_hom_ext _ (fibProdRepresentableBy f g) _ _ (fun _ => rfl) (fun _ => rfl) h₁ h₂

/-- **The lift of two homomorphisms is a homomorphism.** -/
lemma fibProdLift_isMonHom {G : CommGroupSchemeOver S} (b : G.overObj ⟶ B.overObj)
    (e : G.overObj ⟶ E.overObj) (h : b ≫ f = e ≫ g) [IsMonHom b] [IsMonHom e] :
    IsMonHom (fibProdLift f g b e h) := by
  refine isMonHom_of_comp_fibProd_projections _ (fibProdRepresentableBy f g) _ _ _
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · rw [fibProdLift_comp_fst]; infer_instance
  · rw [fibProdLift_comp_snd]; infer_instance

/-! ### The first projection is the base change of `g` -/

end Group

/-- The first projection `B ×_A E → B` is flat as soon as `g` is: it is the base
change of `g` along `f`. -/
theorem flat_fibProdFst (h : Flat g.left) : Flat (fibProdFst f g).left :=
  MorphismProperty.pullback_fst (P := @Flat) _ _ h

/-- The first projection `B ×_A E → B` is surjective as soon as `g` is: it is
the base change of `g` along `f`. -/
theorem surjective_fibProdFst (h : Surjective g.left) : Surjective (fibProdFst f g).left :=
  MorphismProperty.pullback_fst (P := @Surjective) _ _ h

/-- The first projection `B ×_A E → B` is locally of finite presentation as soon
as `g` is: it is the base change of `g` along `f`. -/
theorem lfp_fibProdFst (h : LocallyOfFinitePresentation g.left) :
    LocallyOfFinitePresentation (fibProdFst f g).left :=
  MorphismProperty.pullback_fst (P := @LocallyOfFinitePresentation) _ _ h

end FibProd

end CommGroupSchemeOver
end VasiuICM
