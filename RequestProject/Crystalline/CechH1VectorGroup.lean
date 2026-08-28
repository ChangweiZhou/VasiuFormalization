import RequestProject.Crystalline.ModuleVectorGroup
import RequestProject.Crystalline.OverSchemeFppfDescent

/-!
# Additive Čech `1`-cocycles for a commutative group scheme, and `Ȟ¹(c, O_X)`

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I §§1–2: extensions of an abelian scheme by a vector
  group are classified by `H¹` of the structure sheaf; the classification is set
  up through additive Čech cocycles for a flat cover, and through torsors under
  the additive group `G_a = V(O_S)`.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I §1: the vector group `V(M)` and its functor of points.

## Scope of this module (round M-CRYS 6S, §§2, 4, 5, 6)

This module builds **only** the additive Čech layer for a *fixed* cover:

* the double and triple overlaps of a cover, as actual fibre products
  (`U ⊗ U` and `U ⊗ U ⊗ U` in `Over X`, i.e. `U ×_X U` and `U ×_X U ×_X U`);
* additive `1`-cocycles `a : U ×_X U ⟶ G` with the actual cocycle identity
  `a₁₃ = a₁₂ + a₂₃` (the sign/orientation convention is fixed once, here);
* the actual additive group `Z¹(c)` of cocycles, the actual coboundary
  homomorphism `δ b = p₂^* b - p₁^* b`, the actual subgroup `B¹(c)` of
  coboundaries and the actual quotient group `Ȟ¹(c, G)`;
* refinement maps `r^*` on cocycles and on `Ȟ¹`, with the identity and
  composition laws.

Nothing here identifies `Ȟ¹` with extensions of group schemes; that is
explicitly *not* an objective of this round.

## Main declarations

* `VasiuICM.CechGa.pr₁`, `VasiuICM.CechGa.pr₂`, `VasiuICM.CechGa.pr₃`,
  `VasiuICM.CechGa.p₁₂`, `VasiuICM.CechGa.p₂₃`, `VasiuICM.CechGa.p₁₃` — the
  actual projections of the double and triple overlaps of a cover.
* `VasiuICM.CechGa.IsCocycle` — the additive cocycle identity.
* `VasiuICM.CechGa.Z1`, `VasiuICM.CechGa.Cech1CocycleGa` — the actual additive
  group of `1`-cocycles.
* `VasiuICM.CechGa.deltaHom`, `VasiuICM.CechGa.delta` — the coboundary of a
  `0`-cochain and the coboundary homomorphism `δ`.
* `VasiuICM.CechGa.B1` — the actual subgroup of coboundaries.
* `VasiuICM.CechGa.CechH1`, `VasiuICM.CechGa.cechClass` — the fixed-cover Čech
  group `Z¹(c)/B¹(c)` and the class of a cocycle.
* `VasiuICM.CechGa.refineZ1`, `VasiuICM.CechGa.refineH1` — refinement maps,
  with `VasiuICM.CechGa.refineZ1_id`, `VasiuICM.CechGa.refineZ1_comp`,
  `VasiuICM.CechGa.refineH1_id`, `VasiuICM.CechGa.refineH1_comp`.
* `VasiuICM.CechGa.additiveGroupScheme` — the additive group `G_a = V(O_R)`
  over an affine base, the rank-one specialisation of the module vector group.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace VasiuICM
namespace CechGa

variable {X : Scheme.{u}}

/-! ## 1. Overlaps of a cover

A cover of `X` is an object `U : Over X`; the covering morphism is its structure
morphism `U.hom : U.left ⟶ X`, and the fppf hypothesis is carried separately by
`VasiuICM.IsOverCoverFppf` (see the torsor module).  Mathlib's cartesian monoidal
structure on `Over X` is *given by* the actual fibre product, so `U ⊗ U` is the
actual double overlap `U ×_X U` and `U ⊗ U ⊗ U` the actual triple overlap. -/

variable (U : Over X)

/-- The first projection `U ×_X U ×_X U ⟶ U`. -/
def pr₁ : U ⊗ U ⊗ U ⟶ U := fst _ _

/-- The second projection `U ×_X U ×_X U ⟶ U`. -/
def pr₂ : U ⊗ U ⊗ U ⟶ U := snd _ _ ≫ fst _ _

/-- The third projection `U ×_X U ×_X U ⟶ U`. -/
def pr₃ : U ⊗ U ⊗ U ⟶ U := snd _ _ ≫ snd _ _

/-- The projection `(u₁, u₂, u₃) ↦ (u₁, u₂)` onto the double overlap. -/
def p₁₂ : U ⊗ U ⊗ U ⟶ U ⊗ U := lift (pr₁ U) (pr₂ U)

/-- The projection `(u₁, u₂, u₃) ↦ (u₂, u₃)` onto the double overlap. -/
def p₂₃ : U ⊗ U ⊗ U ⟶ U ⊗ U := lift (pr₂ U) (pr₃ U)

/-- The projection `(u₁, u₂, u₃) ↦ (u₁, u₃)` onto the double overlap. -/
def p₁₃ : U ⊗ U ⊗ U ⟶ U ⊗ U := lift (pr₁ U) (pr₃ U)

@[simp] lemma p₁₂_fst : p₁₂ U ≫ fst _ _ = pr₁ U := lift_fst _ _
@[simp] lemma p₁₂_snd : p₁₂ U ≫ snd _ _ = pr₂ U := lift_snd _ _
@[simp] lemma p₂₃_fst : p₂₃ U ≫ fst _ _ = pr₂ U := lift_fst _ _
@[simp] lemma p₂₃_snd : p₂₃ U ≫ snd _ _ = pr₃ U := lift_snd _ _
@[simp] lemma p₁₃_fst : p₁₃ U ≫ fst _ _ = pr₁ U := lift_fst _ _
@[simp] lemma p₁₃_snd : p₁₃ U ≫ snd _ _ = pr₃ U := lift_snd _ _

/-! ## 2. Additive `1`-cocycles

The orientation convention, fixed once and for all: a `1`-cochain is a morphism
`a : U ×_X U ⟶ G`, and the cocycle identity is

`a₁₃ = a₁₂ + a₂₃`  on  `U ×_X U ×_X U`,

written multiplicatively, because the group structure on the hom-sets of a group
object is Mathlib's multiplicative one. -/

variable (G : CommGroupSchemeOver X)

/-- **The additive Čech cocycle identity** `a₁₃ = a₁₂ + a₂₃` on the triple
overlap (Mazur–Messing I §2; the orientation is fixed here once). -/
def IsCocycle (a : U ⊗ U ⟶ G.overObj) : Prop :=
  p₁₃ U ≫ a = (p₁₂ U ≫ a) * (p₂₃ U ≫ a)

variable {U G}

lemma isCocycle_one : IsCocycle U G (1 : U ⊗ U ⟶ G.overObj) := by
  simp [IsCocycle]

lemma IsCocycle.mul {a b : U ⊗ U ⟶ G.overObj} (ha : IsCocycle U G a)
    (hb : IsCocycle U G b) : IsCocycle U G (a * b) := by
  simp only [IsCocycle, comp_mul] at ha hb ⊢
  rw [ha, hb]
  exact mul_mul_mul_comm _ _ _ _

lemma IsCocycle.inv {a : U ⊗ U ⟶ G.overObj} (ha : IsCocycle U G a) :
    IsCocycle U G a⁻¹ := by
  simp only [IsCocycle, GrpObj.comp_inv] at ha ⊢
  rw [ha, mul_inv]

variable (U G)

/-- **The additive group `Z¹(c, G)` of Čech `1`-cocycles** for the cover
`c = U.hom`, as an actual subgroup of the (additively written) group of
morphisms `U ×_X U ⟶ G`. -/
def Z1 : AddSubgroup (Additive (U ⊗ U ⟶ G.overObj)) where
  carrier := {a | IsCocycle U G (Additive.toMul a)}
  zero_mem' := isCocycle_one
  add_mem' ha hb := IsCocycle.mul ha hb
  neg_mem' ha := IsCocycle.inv ha

/-- A Čech `1`-cocycle for the cover `c = U.hom`: an actual morphism
`U ×_X U ⟶ G` satisfying the actual cocycle identity.  This is the
`Cech1CocycleGa` of the round brief; it is an actual additive commutative group,
not a `Type` with axioms. -/
abbrev Cech1CocycleGa : Type _ := ↥(Z1 U G)

variable {U G}

/-- The underlying morphism `U ×_X U ⟶ G` of a Čech `1`-cocycle. -/
def Cech1CocycleGa.a (z : Cech1CocycleGa U G) : U ⊗ U ⟶ G.overObj :=
  Additive.toMul z.1

/-- A Čech `1`-cocycle satisfies the cocycle identity. -/
theorem Cech1CocycleGa.cocycle (z : Cech1CocycleGa U G) : IsCocycle U G z.a := z.2

/-- Building a Čech `1`-cocycle out of an actual morphism and an actual proof of
the cocycle identity. -/
def Cech1CocycleGa.mk' (a : U ⊗ U ⟶ G.overObj) (h : IsCocycle U G a) :
    Cech1CocycleGa U G := ⟨Additive.ofMul a, h⟩

@[simp] lemma Cech1CocycleGa.a_mk' (a : U ⊗ U ⟶ G.overObj) (h : IsCocycle U G a) :
    (Cech1CocycleGa.mk' a h).a = a := rfl

theorem Cech1CocycleGa.ext' {z w : Cech1CocycleGa U G} (h : z.a = w.a) : z = w :=
  Subtype.ext h

@[simp] lemma Cech1CocycleGa.a_add (z w : Cech1CocycleGa U G) : (z + w).a = z.a * w.a := rfl
@[simp] lemma Cech1CocycleGa.a_zero : (0 : Cech1CocycleGa U G).a = 1 := rfl
@[simp] lemma Cech1CocycleGa.a_neg (z : Cech1CocycleGa U G) : (-z).a = z.a⁻¹ := rfl

/-! ## 3. Zero-cochains and coboundaries

A `0`-cochain is a morphism `b : U ⟶ G`, and

`δ b = p₂^* b - p₁^* b`,

matching the orientation convention of §2. -/

variable (U G)

/-- **The coboundary of a `0`-cochain** `b : U ⟶ G`: the morphism
`δb = p₂^*b - p₁^*b` on the double overlap. -/
def deltaHom (b : U ⟶ G.overObj) : U ⊗ U ⟶ G.overObj :=
  (snd U U ≫ b) / (fst U U ≫ b)

variable {U G}

lemma deltaHom_eq (b : U ⟶ G.overObj) :
    deltaHom U G b = (snd U U ≫ b) * (fst U U ≫ b)⁻¹ := div_eq_mul_inv _ _

lemma comp_deltaHom {Y : Over X} (h : Y ⟶ U ⊗ U) (b : U ⟶ G.overObj) :
    h ≫ deltaHom U G b = (h ≫ snd U U ≫ b) / (h ≫ fst U U ≫ b) := by
  rw [deltaHom, div_eq_mul_inv, comp_mul, GrpObj.comp_inv, div_eq_mul_inv]

/-- **A coboundary is a cocycle.** -/
theorem isCocycle_deltaHom (b : U ⟶ G.overObj) : IsCocycle U G (deltaHom U G b) := by
  have h₁ : p₁₃ U ≫ deltaHom U G b = (pr₃ U ≫ b) / (pr₁ U ≫ b) := by
    rw [comp_deltaHom, ← Category.assoc, ← Category.assoc, p₁₃_fst, p₁₃_snd]
  have h₂ : p₁₂ U ≫ deltaHom U G b = (pr₂ U ≫ b) / (pr₁ U ≫ b) := by
    rw [comp_deltaHom, ← Category.assoc, ← Category.assoc, p₁₂_fst, p₁₂_snd]
  have h₃ : p₂₃ U ≫ deltaHom U G b = (pr₃ U ≫ b) / (pr₂ U ≫ b) := by
    rw [comp_deltaHom, ← Category.assoc, ← Category.assoc, p₂₃_fst, p₂₃_snd]
  rw [IsCocycle, h₁, h₂, h₃, mul_comm]
  exact (div_mul_div_cancel _ _ _).symm

variable (U G)

/-- **The coboundary homomorphism** `δ : C⁰(c) → Z¹(c)`, an actual additive group
homomorphism from the (additively written) group of `0`-cochains to the group of
`1`-cocycles. -/
def delta : Additive (U ⟶ G.overObj) →+ Cech1CocycleGa U G where
  toFun b := Cech1CocycleGa.mk' (deltaHom U G (Additive.toMul b)) (isCocycle_deltaHom _)
  map_zero' := by
    refine Cech1CocycleGa.ext' ?_
    show deltaHom U G (1 : U ⟶ G.overObj) = 1
    simp [deltaHom]
  map_add' b b' := by
    refine Cech1CocycleGa.ext' ?_
    show deltaHom U G (Additive.toMul b * Additive.toMul b')
      = deltaHom U G (Additive.toMul b) * deltaHom U G (Additive.toMul b')
    simp only [deltaHom, comp_mul]
    exact (div_mul_div_comm _ _ _ _).symm

@[simp] lemma delta_a (b : U ⟶ G.overObj) :
    (delta U G (Additive.ofMul b)).a = deltaHom U G b := rfl

/-- **The group `B¹(c, G)` of coboundaries**, an actual subgroup of `Z¹(c, G)`. -/
def B1 : AddSubgroup (Cech1CocycleGa U G) := (delta U G).range

variable {U G}

theorem mem_B1_iff (z : Cech1CocycleGa U G) :
    z ∈ B1 U G ↔ ∃ b : U ⟶ G.overObj, deltaHom U G b = z.a := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨Additive.toMul b, rfl⟩
  · rintro ⟨b, hb⟩
    exact ⟨Additive.ofMul b, Cech1CocycleGa.ext' hb⟩

variable (U G)

/-- **The fixed-cover Čech cohomology group** `Ȟ¹(c, G) = Z¹(c)/B¹(c)`, an actual
quotient of actual additive groups (Mazur–Messing I §2). -/
abbrev CechH1 : Type _ := Cech1CocycleGa U G ⧸ B1 U G

/-- The class of a cocycle in `Ȟ¹(c, G)`. -/
def cechClass (z : Cech1CocycleGa U G) : CechH1 U G := QuotientAddGroup.mk' (B1 U G) z

variable {U G}

@[simp] lemma cechClass_add (z w : Cech1CocycleGa U G) :
    cechClass U G (z + w) = cechClass U G z + cechClass U G w := map_add _ _ _

/-- Two cocycles have the same Čech class exactly when they differ by an actual
coboundary. -/
theorem cechClass_eq_iff (z w : Cech1CocycleGa U G) :
    cechClass U G z = cechClass U G w ↔ ∃ b : U ⟶ G.overObj, deltaHom U G b = w.a / z.a := by
  have h : cechClass U G z = cechClass U G w ↔ w - z ∈ B1 U G := by
    rw [cechClass, cechClass, QuotientAddGroup.mk'_eq_mk']
    constructor
    · rintro ⟨b, hb, hbz⟩
      have : w - z = b := by rw [← hbz]; abel
      exact this ▸ hb
    · intro h
      exact ⟨w - z, h, by abel⟩
  rw [h, mem_B1_iff]
  rfl

/-- A cocycle which is a coboundary has trivial Čech class. -/
theorem cechClass_eq_zero_of_mem_B1 {z : Cech1CocycleGa U G} (hz : z ∈ B1 U G) :
    cechClass U G z = 0 := (QuotientAddGroup.eq_zero_iff z).2 hz

/-! ## 4. Refinement maps

A refinement of the cover `U` by the cover `U'` is a morphism `r : U' ⟶ U` of
`Over X`; the compatibility `r ≫ c = c'` with the covering morphisms is
automatic, since morphisms of `Over X` are morphisms over `X`. -/

variable {U' U'' : Over X}

/-- The map `U' ×_X U' ⟶ U ×_X U` induced by a refinement `r : U' ⟶ U`. -/
def dblMap (r : U' ⟶ U) : U' ⊗ U' ⟶ U ⊗ U := lift (fst _ _ ≫ r) (snd _ _ ≫ r)

/-- The map `U' ×_X U' ×_X U' ⟶ U ×_X U ×_X U` induced by a refinement. -/
def trpMap (r : U' ⟶ U) : U' ⊗ U' ⊗ U' ⟶ U ⊗ U ⊗ U :=
  lift (pr₁ U' ≫ r) (lift (pr₂ U' ≫ r) (pr₃ U' ≫ r))

@[simp] lemma dblMap_fst (r : U' ⟶ U) : dblMap r ≫ fst _ _ = fst _ _ ≫ r := lift_fst _ _
@[simp] lemma dblMap_snd (r : U' ⟶ U) : dblMap r ≫ snd _ _ = snd _ _ ≫ r := lift_snd _ _

@[simp] lemma trpMap_pr₁ (r : U' ⟶ U) : trpMap r ≫ pr₁ U = pr₁ U' ≫ r := lift_fst _ _

@[simp] lemma trpMap_pr₂ (r : U' ⟶ U) : trpMap r ≫ pr₂ U = pr₂ U' ≫ r := by
  rw [pr₂, ← Category.assoc, trpMap, lift_snd, lift_fst]

@[simp] lemma trpMap_pr₃ (r : U' ⟶ U) : trpMap r ≫ pr₃ U = pr₃ U' ≫ r := by
  rw [pr₃, ← Category.assoc, trpMap, lift_snd, lift_snd]

lemma trpMap_p₁₂ (r : U' ⟶ U) : trpMap r ≫ p₁₂ U = p₁₂ U' ≫ dblMap r := by
  refine hom_ext _ _ ?_ ?_
  · rw [Category.assoc, p₁₂_fst, trpMap_pr₁, Category.assoc, dblMap_fst,
      ← Category.assoc, p₁₂_fst]
  · rw [Category.assoc, p₁₂_snd, trpMap_pr₂, Category.assoc, dblMap_snd,
      ← Category.assoc, p₁₂_snd]

lemma trpMap_p₂₃ (r : U' ⟶ U) : trpMap r ≫ p₂₃ U = p₂₃ U' ≫ dblMap r := by
  refine hom_ext _ _ ?_ ?_
  · rw [Category.assoc, p₂₃_fst, trpMap_pr₂, Category.assoc, dblMap_fst,
      ← Category.assoc, p₂₃_fst]
  · rw [Category.assoc, p₂₃_snd, trpMap_pr₃, Category.assoc, dblMap_snd,
      ← Category.assoc, p₂₃_snd]

lemma trpMap_p₁₃ (r : U' ⟶ U) : trpMap r ≫ p₁₃ U = p₁₃ U' ≫ dblMap r := by
  refine hom_ext _ _ ?_ ?_
  · rw [Category.assoc, p₁₃_fst, trpMap_pr₁, Category.assoc, dblMap_fst,
      ← Category.assoc, p₁₃_fst]
  · rw [Category.assoc, p₁₃_snd, trpMap_pr₃, Category.assoc, dblMap_snd,
      ← Category.assoc, p₁₃_snd]

lemma dblMap_id (U : Over X) : dblMap (𝟙 U) = 𝟙 (U ⊗ U) := by
  refine hom_ext _ _ ?_ ?_ <;> simp [dblMap]

lemma dblMap_comp (r : U'' ⟶ U') (s : U' ⟶ U) : dblMap (r ≫ s) = dblMap r ≫ dblMap s := by
  refine hom_ext _ _ ?_ ?_ <;> simp [dblMap]

/-- **Pullback of the cocycle identity along a refinement.** -/
theorem IsCocycle.refine {a : U ⊗ U ⟶ G.overObj} (ha : IsCocycle U G a) (r : U' ⟶ U) :
    IsCocycle U' G (dblMap r ≫ a) := by
  have key : ∀ (p : U' ⊗ U' ⊗ U' ⟶ U' ⊗ U') (q : U ⊗ U ⊗ U ⟶ U ⊗ U),
      trpMap r ≫ q = p ≫ dblMap r → p ≫ dblMap r ≫ a = trpMap r ≫ q ≫ a := by
    intro p q hpq
    rw [← Category.assoc, ← hpq, Category.assoc]
  rw [IsCocycle, key _ _ (trpMap_p₁₃ r), key _ _ (trpMap_p₁₂ r), key _ _ (trpMap_p₂₃ r),
    ha, comp_mul]

variable (G)

/-- **Refinement of cocycles** `r^* : Z¹(c) → Z¹(c')`, an actual additive group
homomorphism. -/
def refineZ1 (r : U' ⟶ U) : Cech1CocycleGa U G →+ Cech1CocycleGa U' G where
  toFun z := Cech1CocycleGa.mk' (dblMap r ≫ z.a) (z.cocycle.refine r)
  map_zero' := by
    refine Cech1CocycleGa.ext' ?_
    show dblMap r ≫ (1 : U ⊗ U ⟶ G.overObj) = 1
    simp
  map_add' z w := by
    refine Cech1CocycleGa.ext' ?_
    show dblMap r ≫ (z.a * w.a) = (dblMap r ≫ z.a) * (dblMap r ≫ w.a)
    exact comp_mul _ _ _

@[simp] lemma refineZ1_a (r : U' ⟶ U) (z : Cech1CocycleGa U G) :
    (refineZ1 G r z).a = dblMap r ≫ z.a := rfl

/-- **Refinement carries coboundaries to coboundaries**: `r^*(δb) = δ(r^*b)`. -/
theorem refineZ1_delta (r : U' ⟶ U) (b : U ⟶ G.overObj) :
    refineZ1 G r (delta U G (Additive.ofMul b)) = delta U' G (Additive.ofMul (r ≫ b)) := by
  refine Cech1CocycleGa.ext' ?_
  rw [refineZ1_a, delta_a, delta_a, comp_deltaHom, deltaHom, ← Category.assoc,
    ← Category.assoc, dblMap_fst, dblMap_snd, Category.assoc, Category.assoc]

theorem refineZ1_mem_B1 (r : U' ⟶ U) {z : Cech1CocycleGa U G} (hz : z ∈ B1 U G) :
    refineZ1 G r z ∈ B1 U' G := by
  obtain ⟨b, hb⟩ := (mem_B1_iff z).1 hz
  refine (mem_B1_iff _).2 ⟨r ≫ b, ?_⟩
  rw [refineZ1_a, ← hb, comp_deltaHom, deltaHom]
  simp [dblMap]

/-- **Refinement on Čech cohomology** `r^* : Ȟ¹(c, G) → Ȟ¹(c', G)`. -/
def refineH1 (r : U' ⟶ U) : CechH1 U G →+ CechH1 U' G :=
  QuotientAddGroup.map _ _ (refineZ1 G r) (fun _ hz => refineZ1_mem_B1 G r hz)

@[simp] lemma refineH1_class (r : U' ⟶ U) (z : Cech1CocycleGa U G) :
    refineH1 G r (cechClass U G z) = cechClass U' G (refineZ1 G r z) := rfl

/-- **Identity law for refinement**, at the level of cocycles. -/
theorem refineZ1_id (U : Over X) :
    refineZ1 G (𝟙 U) = AddMonoidHom.id (Cech1CocycleGa U G) := by
  refine AddMonoidHom.ext fun z => Cech1CocycleGa.ext' ?_
  rw [refineZ1_a, dblMap_id, Category.id_comp]
  rfl

/-- **Composition law for refinement**, at the level of cocycles. -/
theorem refineZ1_comp (r : U'' ⟶ U') (s : U' ⟶ U) :
    refineZ1 G (r ≫ s) = (refineZ1 G r).comp (refineZ1 G s) := by
  refine AddMonoidHom.ext fun z => Cech1CocycleGa.ext' ?_
  rw [refineZ1_a, dblMap_comp, Category.assoc]
  rfl

/-- **Identity law for refinement**, on Čech cohomology. -/
theorem refineH1_id (U : Over X) :
    refineH1 G (𝟙 U) = AddMonoidHom.id (CechH1 U G) := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | H w =>
      show cechClass U G (refineZ1 G (𝟙 U) w) = cechClass U G w
      rw [refineZ1_id]
      rfl

/-- **Composition law for refinement**, on Čech cohomology. -/
theorem refineH1_comp (r : U'' ⟶ U') (s : U' ⟶ U) :
    refineH1 G (r ≫ s) = (refineH1 G r).comp (refineH1 G s) := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | H w =>
      show cechClass U'' G (refineZ1 G (r ≫ s) w)
        = cechClass U'' G (refineZ1 G r (refineZ1 G s w))
      rw [refineZ1_comp]
      rfl

/-! ## 5. The additive group `G_a = V(O_S)`

The coefficient group is not an abstract additive sheaf but the actual rank-one
specialisation of the module vector group of
`RequestProject/Crystalline/ModuleVectorGroup.lean`. -/

/-- **The additive group scheme `G_a = V(O_R)` over an affine base `Spec R`**:
the rank-one specialisation of the module vector group `V(M)`, i.e.
`Spec (Sym_R R) = Spec R[t]` with its actual additive group law (Messing LNM 264,
I §1). -/
def additiveGroupScheme (R : CommRingCat.{u}) : CommGroupSchemeOver (Spec R) :=
  moduleVectorGroup R R

@[simp] lemma additiveGroupScheme_carrier (R : CommRingCat.{u}) :
    (additiveGroupScheme R).carrier = Spec (ModuleVectorGroup.symRing R R) := rfl

end CechGa
end VasiuICM

end
