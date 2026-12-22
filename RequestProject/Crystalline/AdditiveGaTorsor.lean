import RequestProject.Crystalline.CechH1VectorGroup

/-!
# Additive torsors under a commutative group scheme

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I §§1–2: the torsors under the additive group which
  underlie extensions of an abelian scheme by a vector group.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I:
  the same torsor-theoretic mechanism.

## Scope of this module (round M-CRYS 6S, §7)

* the trivial torsor `G ×_X Y ⟶ Y` and its translation automorphisms, together
  with the theorem that **every** equivariant endomorphism of the trivial torsor
  over `Y` lying over `Y` is such a translation
  (`VasiuICM.CechGa.eq_transl_of_equivariant`), the translation parameter being
  unique (`VasiuICM.CechGa.transl_injective`);
* `VasiuICM.CechGa.GaTorsor` — the smallest source-faithful notion of an
  additive torsor: an actual `X`-scheme `T ⟶ X` with an actual action
  `G ×_X T ⟶ T`, the actual unit and associativity identities, and the actual
  torsor comparison `G ×_X T ⟶ T ×_X T`, `(g, t) ↦ (g · t, t)`, required to be
  an actual isomorphism (not a pointwise existential).

There is deliberately **no** group law on `T`: a torsor is not yet a group
extension, and no statement of this module relates torsors to extensions.

## Main declarations

* `VasiuICM.CechGa.zeroSection`, `VasiuICM.CechGa.actTriv`,
  `VasiuICM.CechGa.actProd`, `VasiuICM.CechGa.IsEquivariantMap`,
  `VasiuICM.CechGa.IsEquivariant`, `VasiuICM.CechGa.IsEquivariantMap.comp`,
  `VasiuICM.CechGa.IsEquivariantMap.inv`.
* `VasiuICM.CechGa.transl`, `VasiuICM.CechGa.transl_comp`,
  `VasiuICM.CechGa.transl_injective`,
  `VasiuICM.CechGa.isEquivariant_transl`,
  `VasiuICM.CechGa.eq_transl_of_equivariant`.
* `VasiuICM.CechGa.GaTorsor`, `VasiuICM.CechGa.GaTorsor.compare`,
  `VasiuICM.CechGa.GaTorsor.trivial`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace VasiuICM
namespace CechGa

variable {X : Scheme.{u}} {G : CommGroupSchemeOver X}

/-! ## 1. The trivial torsor and its translations

For an object `Y` of `Over X` the *trivial* `G`-torsor over `Y` is the actual
fibre product `G ×_X Y ⟶ Y`, with `G` acting on the first factor. -/

variable (G) in
/-- The zero section `Y ⟶ G ×_X Y`, `y ↦ (0, y)`. -/
def zeroSection (Y : Over X) : Y ⟶ G.overObj ⊗ Y := lift 1 (𝟙 Y)

@[reassoc (attr := simp)] lemma zeroSection_fst (Y : Over X) :
    zeroSection G Y ≫ fst _ _ = (1 : Y ⟶ G.overObj) := lift_fst _ _

@[reassoc (attr := simp)] lemma zeroSection_snd (Y : Over X) :
    zeroSection G Y ≫ snd _ _ = 𝟙 Y := lift_snd _ _

variable (G) in
/-- The action of `G` on the trivial torsor `G ×_X Y ⟶ Y`: the actual morphism
`G ×_X (G ×_X Y) ⟶ G ×_X Y`, `(g, (h, y)) ↦ (g + h, y)`. -/
def actTriv (Y : Over X) : G.overObj ⊗ (G.overObj ⊗ Y) ⟶ G.overObj ⊗ Y :=
  lift ((fst _ _) * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)

@[reassoc (attr := simp)] lemma actTriv_fst (Y : Over X) :
    actTriv G Y ≫ fst _ _ = (fst _ _) * (snd _ _ ≫ fst _ _) := lift_fst _ _

@[reassoc (attr := simp)] lemma actTriv_snd (Y : Over X) :
    actTriv G Y ≫ snd _ _ = snd _ _ ≫ snd _ _ := lift_snd _ _

variable (G) in
/-- The action induced on `T ×_X Y` by an action `act` of `G` on `T`:
`(g, (t, y)) ↦ (g · t, y)`. -/
def actProd {T : Over X} (act : G.overObj ⊗ T ⟶ T) (Y : Over X) :
    G.overObj ⊗ (T ⊗ Y) ⟶ T ⊗ Y :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ act) (snd _ _ ≫ snd _ _)

@[reassoc (attr := simp)] lemma actProd_fst {T : Over X} (act : G.overObj ⊗ T ⟶ T)
    (Y : Over X) : actProd G act Y ≫ fst _ _
      = lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ act := lift_fst _ _

@[reassoc (attr := simp)] lemma actProd_snd {T : Over X} (act : G.overObj ⊗ T ⟶ T)
    (Y : Over X) : actProd G act Y ≫ snd _ _ = snd _ _ ≫ snd _ _ := lift_snd _ _

/-- The induced action on `G ×_X Y` for the translation action of `G` on itself
is the action `actTriv` on the trivial torsor. -/
lemma actProd_mul (Y : Over X) : actProd G (μ[G.overObj]) Y = actTriv G Y := by
  rw [actProd, actTriv, Hom.mul_def]

/-- **Equivariance** of a morphism `u : A ⟶ B` for actions `α : G ×_X A ⟶ A` and
`β : G ×_X B ⟶ B` of the group scheme `G`: `u (g · x) = g · u x`. -/
def IsEquivariantMap {A B : Over X} (α : G.overObj ⊗ A ⟶ A) (β : G.overObj ⊗ B ⟶ B)
    (u : A ⟶ B) : Prop :=
  lift (fst _ _) (snd _ _ ≫ u) ≫ β = α ≫ u

/-- The morphism `G ×_X A ⟶ G ×_X B`, `(g, x) ↦ (g, u x)`, induced by `u`. -/
lemma lift_fst_snd_comp {A B C : Over X} (u : A ⟶ B) (v : B ⟶ C) :
    lift (fst G.overObj A) (snd _ _ ≫ (u ≫ v))
      = lift (fst _ _) (snd _ _ ≫ u) ≫ lift (fst _ _) (snd _ _ ≫ v) := by
  refine hom_ext _ _ ?_ ?_ <;> simp

/-- Equivariant maps compose. -/
theorem IsEquivariantMap.comp {A B C : Over X} {actA : G.overObj ⊗ A ⟶ A}
    {actB : G.overObj ⊗ B ⟶ B} {actC : G.overObj ⊗ C ⟶ C} {u : A ⟶ B} {v : B ⟶ C}
    (hu : IsEquivariantMap actA actB u) (hv : IsEquivariantMap actB actC v) :
    IsEquivariantMap actA actC (u ≫ v) := by
  rw [IsEquivariantMap, lift_fst_snd_comp, Category.assoc, hv, ← Category.assoc, hu,
    Category.assoc]

/-- The identity is equivariant. -/
theorem isEquivariantMap_id {A : Over X} (α : G.overObj ⊗ A ⟶ A) :
    IsEquivariantMap α α (𝟙 A) := by
  rw [IsEquivariantMap, Category.comp_id]
  simp

/-- The inverse of an invertible equivariant map is equivariant. -/
theorem IsEquivariantMap.inv {A B : Over X} {actA : G.overObj ⊗ A ⟶ A}
    {actB : G.overObj ⊗ B ⟶ B} {u : A ⟶ B} {u' : B ⟶ A} (huu' : u ≫ u' = 𝟙 A)
    (hu'u : u' ≫ u = 𝟙 B) (hu : IsEquivariantMap actA actB u) :
    IsEquivariantMap actB actA u' := by
  have hL : lift (fst G.overObj B) (snd _ _ ≫ u') ≫ lift (fst _ _) (snd _ _ ≫ u) = 𝟙 _ := by
    rw [← lift_fst_snd_comp, hu'u]
    simp
  have h₁ : lift (fst G.overObj B) (snd _ _ ≫ u') ≫ actA ≫ u = actB := by
    rw [← hu, ← Category.assoc, hL, Category.id_comp]
  calc lift (fst G.overObj B) (snd _ _ ≫ u') ≫ actA
      = lift (fst _ _) (snd _ _ ≫ u') ≫ actA ≫ (u ≫ u') := by rw [huu', Category.comp_id]
    _ = (lift (fst _ _) (snd _ _ ≫ u') ≫ actA ≫ u) ≫ u' := by
        rw [Category.assoc, Category.assoc]
    _ = actB ≫ u' := by rw [h₁]

/-- **Equivariance** of a morphism `u : G ×_X Y ⟶ T ×_X Y` for the trivial action
on the source and the induced action on the target. -/
def IsEquivariant {T Y : Over X} (act : G.overObj ⊗ T ⟶ T)
    (u : G.overObj ⊗ Y ⟶ T ⊗ Y) : Prop :=
  IsEquivariantMap (actTriv G Y) (actProd G act Y) u

variable (G) in
/-- **Translation of the trivial torsor** by a section `a : Y ⟶ G`: the actual
morphism `G ×_X Y ⟶ G ×_X Y`, `(g, y) ↦ (g + a y, y)`. -/
def transl {Y : Over X} (a : Y ⟶ G.overObj) : G.overObj ⊗ Y ⟶ G.overObj ⊗ Y :=
  lift ((fst _ _) * (snd _ _ ≫ a)) (snd _ _)

@[reassoc (attr := simp)] lemma transl_fst {Y : Over X} (a : Y ⟶ G.overObj) :
    transl G a ≫ fst _ _ = (fst _ _) * (snd _ _ ≫ a) := lift_fst _ _

@[reassoc (attr := simp)] lemma transl_snd {Y : Over X} (a : Y ⟶ G.overObj) :
    transl G a ≫ snd _ _ = snd _ _ := lift_snd _ _

@[simp] lemma transl_one (Y : Over X) : transl G (1 : Y ⟶ G.overObj) = 𝟙 _ := by
  simp [transl]

/-- **Composing translations adds the parameters.** -/
@[simp] lemma transl_comp {Y : Over X} (a b : Y ⟶ G.overObj) :
    transl G a ≫ transl G b = transl G (a * b) := by
  refine hom_ext _ _ ?_ ?_ <;> simp [transl, MonObj.comp_mul, mul_assoc]

/-- Reading off the parameter of a translation. -/
@[simp] lemma zeroSection_transl {Y : Over X} (a : Y ⟶ G.overObj) :
    zeroSection G Y ≫ transl G a ≫ fst _ _ = a := by
  simp [transl, MonObj.comp_mul]

/-- **A translation determines its parameter.** -/
theorem transl_injective {Y : Over X} {a b : Y ⟶ G.overObj}
    (h : transl G a = transl G b) : a = b := by
  rw [← zeroSection_transl (G := G) a, ← zeroSection_transl (G := G) b, h]

/-- A translation is an actual isomorphism, with inverse the translation by the
negated parameter. -/
instance isIso_transl {Y : Over X} (a : Y ⟶ G.overObj) : IsIso (transl G a) :=
  ⟨transl G a⁻¹, by simp, by simp⟩

/-- Translations are equivariant for the trivial action. -/
theorem isEquivariant_transl {Y : Over X} (a : Y ⟶ G.overObj) :
    IsEquivariant (T := G.overObj) μ[G.overObj] (transl G a) := by
  rw [IsEquivariant, actProd_mul, IsEquivariantMap]
  refine hom_ext _ _ ?_ ?_ <;> simp [MonObj.comp_mul, mul_assoc]

/-- **Every equivariant endomorphism of the trivial torsor over `Y` which lies
over `Y` is a translation** — the additive-torsor form of "the automorphisms of
the trivial additive torsor are the translations". -/
theorem eq_transl_of_equivariant {Y : Over X} (θ : G.overObj ⊗ Y ⟶ G.overObj ⊗ Y)
    (hover : θ ≫ snd _ _ = snd _ _)
    (hequiv : IsEquivariant (T := G.overObj) μ[G.overObj] θ) :
    θ = transl G (zeroSection G Y ≫ θ ≫ fst _ _) := by
  rw [IsEquivariant, actProd_mul, IsEquivariantMap] at hequiv
  set ζ : G.overObj ⊗ Y ⟶ G.overObj ⊗ (G.overObj ⊗ Y) :=
    lift (fst _ _) (snd _ _ ≫ zeroSection G Y) with hζ
  have hζ₁ : ζ ≫ actTriv G Y = 𝟙 _ := by
    refine hom_ext _ _ ?_ ?_ <;> simp [hζ, MonObj.comp_mul]
  have hkey := congrArg (fun t => ζ ≫ t) hequiv
  try simp only at hkey
  rw [← Category.assoc ζ (actTriv G Y) θ, hζ₁, Category.id_comp] at hkey
  rw [← hkey]
  refine hom_ext _ _ ?_ ?_ <;> simp [hζ, transl, MonObj.comp_mul, hover]

/-- The translation parameter of a composite of translations, extracted through
the zero section. -/
lemma transl_uniq {Y : Over X} {a : Y ⟶ G.overObj} {θ : G.overObj ⊗ Y ⟶ G.overObj ⊗ Y}
    (h : θ = transl G a) : zeroSection G Y ≫ θ ≫ fst _ _ = a := by
  rw [h, zeroSection_transl]

/-! ## 2. Additive torsors

An additive torsor over `X` under `G` is an actual object `T` of `Over X` — so
an actual morphism `T ⟶ X` — with an actual action of `G` and an actual torsor
comparison isomorphism. -/

variable (G) in
/-- **An additive `G`-torsor over `X`** (Mazur–Messing I §2).

The data are an actual `X`-scheme `carrier` (whose structure morphism is the
projection `T ⟶ X`), an actual action morphism `act : G ×_X T ⟶ T`, the actual
unit and associativity identities, and the requirement that the actual torsor
comparison `(g, t) ↦ (g · t, t) : G ×_X T ⟶ T ×_X T` be an actual isomorphism.

There is deliberately **no** group law on `carrier`: a torsor is not yet a group
extension. -/
structure GaTorsor where
  /-- The actual `X`-scheme underlying the torsor; its structure morphism is the
  projection `T ⟶ X`. -/
  carrier : Over X
  /-- The actual action `G ×_X T ⟶ T`. -/
  act : G.overObj ⊗ carrier ⟶ carrier
  /-- `0 · t = t`. -/
  one_act : zeroSection G carrier ≫ act = 𝟙 carrier
  /-- `(g + h) · t = g · (h · t)`. -/
  mul_act : actTriv G carrier ≫ act = lift (fst _ _) (snd _ _ ≫ act) ≫ act
  /-- **The torsor comparison** `(g, t) ↦ (g · t, t)` is an actual isomorphism. -/
  compare_isIso : IsIso (lift act (snd G.overObj carrier))

namespace GaTorsor

variable (T : GaTorsor G)

/-- The torsor comparison morphism `G ×_X T ⟶ T ×_X T`, `(g, t) ↦ (g · t, t)`. -/
def compare : G.overObj ⊗ T.carrier ⟶ T.carrier ⊗ T.carrier :=
  lift T.act (snd _ _)

instance : IsIso T.compare := T.compare_isIso

/-- The projection of the torsor to the base, an actual morphism of schemes. -/
abbrev proj : T.carrier.left ⟶ X := T.carrier.hom

/-- **The trivial torsor** `G` acting on itself by translation — a non-vacuity
witness for `GaTorsor`. -/
def trivial (G : CommGroupSchemeOver X) : GaTorsor G where
  carrier := G.overObj
  act := μ[G.overObj]
  one_act := by
    have h : (fst G.overObj G.overObj) * (snd _ _) = μ[G.overObj] := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [← h]
    simp [MonObj.comp_mul]
  mul_act := by
    have h : (fst G.overObj G.overObj) * (snd _ _) = μ[G.overObj] := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [← h, actTriv]
    simp [MonObj.comp_mul, mul_assoc]
  compare_isIso := by
    have h : (fst G.overObj G.overObj) * (snd _ _) = μ[G.overObj] := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    refine ⟨lift ((fst _ _) / (snd _ _)) (snd _ _), ?_, ?_⟩ <;>
      refine hom_ext _ _ ?_ ?_ <;>
        simp [← h, GrpObj.comp_div, MonObj.comp_mul]

end GaTorsor

end CechGa
end VasiuICM

end
