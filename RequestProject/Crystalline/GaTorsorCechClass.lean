import RequestProject.Crystalline.AdditiveGaTorsor

/-!
# Trivialized additive torsors and their Čech classes

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I §2: a torsor trivialized over a cover gives a
  transition cocycle on the double overlap; changing the trivialization changes
  the cocycle by a coboundary, so the Čech class is well defined.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I.

## Scope of this module (round M-CRYS 6S, §8)

Given an additive `G`-torsor `T ⟶ X` (`VasiuICM.CechGa.GaTorsor`) and a
trivialization of `T` over a cover `U`, this module constructs the transition
automorphism on the double overlap `U ×_X U`, extracts from it — using the fact
that the equivariant automorphisms of the trivial torsor are the translations —
the actual transition section `a : U ×_X U ⟶ G`, proves the triple-overlap
cocycle law, and shows that changing the trivialization by a `0`-cochain
`b : U ⟶ G` changes `a` by exactly the coboundary `δb`.  Hence a well-defined
class in `Ȟ¹(c, G)`.

Nothing here relates torsors to extensions of group schemes.

## Main declarations

* `VasiuICM.CechGa.pullMap` — the morphism `A ×_X W ⟶ A ×_X U` induced by
  `f : W ⟶ U`.
* `VasiuICM.CechGa.Trivialization` — an actual equivariant isomorphism
  `G ×_X U ≅ T ×_X U` over `U`.
* `VasiuICM.CechGa.Trivialization.pull`, `VasiuICM.CechGa.Trivialization.pullInv`
  — its pullback along a morphism `f : W ⟶ U`, an actual isomorphism, with
  `VasiuICM.CechGa.Trivialization.pull_equivariant`.
* `VasiuICM.CechGa.Trivialization.transAut`,
  `VasiuICM.CechGa.Trivialization.transSec`,
  `VasiuICM.CechGa.Trivialization.transAut_eq_transl` — the comparison
  automorphism of two pullbacks and its translation parameter.
* `VasiuICM.CechGa.Trivialization.transition`,
  `VasiuICM.CechGa.Trivialization.isCocycle_transition`,
  `VasiuICM.CechGa.Trivialization.cocycle`,
  `VasiuICM.CechGa.Trivialization.cechClass`.
* `VasiuICM.CechGa.Trivialization.twist`,
  `VasiuICM.CechGa.Trivialization.transition_twist`,
  `VasiuICM.CechGa.Trivialization.cechClass_twist`.
* `VasiuICM.CechGa.GaTorsor.selfTrivialization`,
  `VasiuICM.CechGa.GaTorsor.canonicalCechClass` — every torsor is trivialized
  over its own total space, by the torsor comparison itself, so it has a Čech
  class for that cover.
* `VasiuICM.CechGa.GaTorsor.idTrivialization`,
  `VasiuICM.CechGa.GaTorsor.transition_idTrivialization`,
  `VasiuICM.CechGa.GaTorsor.cechClass_idTrivialization` — the trivial torsor with
  its identity trivialization has vanishing Čech class.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace VasiuICM
namespace CechGa

variable {X : Scheme.{u}} {G : CommGroupSchemeOver X}

/-! ## 1. Base change of a product along a morphism -/

/-- The morphism `A ×_X W ⟶ A ×_X U`, `(x, w) ↦ (x, f w)`, induced by
`f : W ⟶ U`. -/
def pullMap (A : Over X) {W U : Over X} (f : W ⟶ U) : A ⊗ W ⟶ A ⊗ U :=
  lift (fst _ _) (snd _ _ ≫ f)

@[reassoc (attr := simp)] lemma pullMap_fst (A : Over X) {W U : Over X} (f : W ⟶ U) :
    pullMap A f ≫ fst _ _ = fst _ _ := lift_fst _ _

@[reassoc (attr := simp)] lemma pullMap_snd (A : Over X) {W U : Over X} (f : W ⟶ U) :
    pullMap A f ≫ snd _ _ = snd _ _ ≫ f := lift_snd _ _

@[simp] lemma pullMap_id (A U : Over X) : pullMap A (𝟙 U) = 𝟙 _ := by
  refine hom_ext _ _ ?_ ?_ <;> simp

lemma pullMap_comp (A : Over X) {W' W U : Over X} (h : W' ⟶ W) (f : W ⟶ U) :
    pullMap A (h ≫ f) = pullMap A h ≫ pullMap A f := by
  refine hom_ext _ _ ?_ ?_ <;> simp

@[reassoc] lemma zeroSection_pullMap {W U : Over X} (f : W ⟶ U) :
    zeroSection G W ≫ pullMap G.overObj f = f ≫ zeroSection G U := by
  refine hom_ext _ _ ?_ ?_ <;> simp [zeroSection]

/-- Compatibility of the action on the trivial torsor with base change. -/
lemma actTriv_pullMap {W U : Over X} (f : W ⟶ U) :
    lift (fst _ _) (snd _ _ ≫ pullMap G.overObj f) ≫ actTriv G U
      = actTriv G W ≫ pullMap G.overObj f := by
  refine hom_ext _ _ ?_ ?_ <;> simp [MonObj.comp_mul]

/-! ## 2. Trivializations of a torsor over a cover -/

variable {T : GaTorsor G} {U : Over X}

variable (T U) in
/-- **A trivialization of the torsor `T` over the cover `U`**: an actual
isomorphism `G ×_X U ≅ T ×_X U` over `U` which is equivariant for the actions of
`G`.  (No local existential: the isomorphism is part of the data.) -/
structure Trivialization where
  /-- The comparison morphism `G ×_X U ⟶ T ×_X U`. -/
  hom : G.overObj ⊗ U ⟶ T.carrier ⊗ U
  /-- Its inverse. -/
  inv : T.carrier ⊗ U ⟶ G.overObj ⊗ U
  /-- The two morphisms are mutually inverse. -/
  hom_inv_id : hom ≫ inv = 𝟙 _
  /-- The two morphisms are mutually inverse. -/
  inv_hom_id : inv ≫ hom = 𝟙 _
  /-- The comparison is a morphism over `U`. -/
  homOver : hom ≫ snd _ _ = snd _ _
  /-- The comparison is equivariant. -/
  equivariant : IsEquivariant T.act hom

namespace Trivialization

variable (φ : Trivialization T U)

/-- The inverse of a trivialization is a morphism over `U`. -/
@[reassoc (attr := simp)] lemma inv_over : φ.inv ≫ snd _ _ = snd _ _ := by
  rw [← φ.homOver, ← Category.assoc, φ.inv_hom_id, Category.id_comp]

@[reassoc (attr := simp)] lemma hom_over : φ.hom ≫ snd _ _ = snd _ _ := φ.homOver

@[reassoc (attr := simp)] lemma hom_inv : φ.hom ≫ φ.inv = 𝟙 _ := φ.hom_inv_id

@[reassoc (attr := simp)] lemma inv_hom : φ.inv ≫ φ.hom = 𝟙 _ := φ.inv_hom_id

/-- The inverse of a trivialization is equivariant. -/
lemma inv_equivariant :
    IsEquivariantMap (actProd G T.act U) (actTriv G U) φ.inv :=
  IsEquivariantMap.inv φ.hom_inv_id φ.inv_hom_id φ.equivariant

variable {W : Over X}

/-- **Pullback of a trivialization** along `f : W ⟶ U`: the actual isomorphism
`G ×_X W ⟶ T ×_X W` obtained from `φ` by base change. -/
def pull (f : W ⟶ U) : G.overObj ⊗ W ⟶ T.carrier ⊗ W :=
  lift (pullMap G.overObj f ≫ φ.hom ≫ fst _ _) (snd _ _)

/-- The inverse of the pullback of a trivialization. -/
def pullInv (f : W ⟶ U) : T.carrier ⊗ W ⟶ G.overObj ⊗ W :=
  lift (pullMap T.carrier f ≫ φ.inv ≫ fst _ _) (snd _ _)

@[reassoc (attr := simp)] lemma pull_fst (f : W ⟶ U) :
    φ.pull f ≫ fst _ _ = pullMap G.overObj f ≫ φ.hom ≫ fst _ _ := lift_fst _ _

@[reassoc (attr := simp)] lemma pull_snd (f : W ⟶ U) : φ.pull f ≫ snd _ _ = snd _ _ :=
  lift_snd _ _

@[reassoc (attr := simp)] lemma pullInv_fst (f : W ⟶ U) :
    φ.pullInv f ≫ fst _ _ = pullMap T.carrier f ≫ φ.inv ≫ fst _ _ := lift_fst _ _

@[reassoc (attr := simp)] lemma pullInv_snd (f : W ⟶ U) :
    φ.pullInv f ≫ snd _ _ = snd _ _ := lift_snd _ _

/-- The pullback of `φ` compared with `φ` itself. -/
@[reassoc] lemma pull_pullMap (f : W ⟶ U) :
    φ.pull f ≫ pullMap T.carrier f = pullMap G.overObj f ≫ φ.hom := by
  refine hom_ext _ _ ?_ ?_ <;> simp

@[reassoc] lemma pullInv_pullMap (f : W ⟶ U) :
    φ.pullInv f ≫ pullMap G.overObj f = pullMap T.carrier f ≫ φ.inv := by
  refine hom_ext _ _ ?_ ?_ <;> simp

@[reassoc (attr := simp)] lemma pull_pullInv (f : W ⟶ U) :
    φ.pull f ≫ φ.pullInv f = 𝟙 _ := by
  refine hom_ext _ _ ?_ ?_
  · rw [Category.assoc, pullInv_fst, ← Category.assoc, pull_pullMap, Category.assoc,
      φ.hom_inv_assoc, pullMap_fst, Category.id_comp]
  · simp

@[reassoc (attr := simp)] lemma pullInv_pull (f : W ⟶ U) :
    φ.pullInv f ≫ φ.pull f = 𝟙 _ := by
  refine hom_ext _ _ ?_ ?_
  · rw [Category.assoc, pull_fst, ← Category.assoc, pullInv_pullMap, Category.assoc,
      φ.inv_hom_assoc, pullMap_fst, Category.id_comp]
  · simp

/-- Naturality of the pullback of a trivialization. -/
@[reassoc] lemma pull_naturality {W' : Over X} (h : W' ⟶ W) (f : W ⟶ U) :
    pullMap G.overObj h ≫ φ.pull f = φ.pull (h ≫ f) ≫ pullMap T.carrier h := by
  refine hom_ext _ _ ?_ ?_ <;> simp [pullMap_comp]

@[reassoc] lemma pullInv_naturality {W' : Over X} (h : W' ⟶ W) (f : W ⟶ U) :
    pullMap T.carrier h ≫ φ.pullInv f = φ.pullInv (h ≫ f) ≫ pullMap G.overObj h := by
  refine hom_ext _ _ ?_ ?_ <;> simp [pullMap_comp]

/-- **The pullback of a trivialization is equivariant.** -/
theorem pull_equivariant (f : W ⟶ U) : IsEquivariant T.act (φ.pull f) := by
  have hcomp : lift (fst G.overObj (G.overObj ⊗ U)) (snd _ _ ≫ φ.hom)
      ≫ lift (fst G.overObj (T.carrier ⊗ U)) (snd _ _ ≫ fst T.carrier U)
      = lift (fst _ _) (snd _ _ ≫ φ.hom ≫ fst T.carrier U) := by
    refine hom_ext _ _ ?_ ?_ <;> simp
  have hphi : lift (fst _ _) (snd _ _ ≫ φ.hom ≫ fst _ _) ≫ T.act
      = actTriv G U ≫ φ.hom ≫ fst _ _ := by
    have h := congrArg (fun t => t ≫ fst T.carrier U) φ.equivariant
    simp only [Category.assoc, actProd_fst] at h
    rw [← hcomp, Category.assoc]
    exact h
  rw [IsEquivariant, IsEquivariantMap]
  refine hom_ext _ _ ?_ ?_
  · have hm : lift (fst G.overObj (G.overObj ⊗ W)) (snd _ _ ≫ pullMap G.overObj f)
        ≫ lift (fst _ _) (snd _ _ ≫ φ.hom ≫ fst _ _)
        = lift (fst _ _) (snd _ _ ≫ φ.pull f ≫ fst _ _) := by
      refine hom_ext _ _ ?_ ?_ <;> simp
    have h₀ : lift (fst G.overObj (G.overObj ⊗ W)) (snd _ _ ≫ φ.pull f)
        ≫ actProd G T.act W ≫ fst _ _
        = lift (fst _ _) (snd _ _ ≫ φ.pull f ≫ fst _ _) ≫ T.act := by
      rw [actProd_fst, ← Category.assoc]
      congr 1
      refine hom_ext _ _ ?_ ?_ <;> simp
    rw [Category.assoc, h₀, ← hm, Category.assoc, hphi, ← Category.assoc,
      actTriv_pullMap, Category.assoc, Category.assoc, pull_fst]
  · simp

/-! ## 3. The transition cocycle -/

/-- **The comparison automorphism** of the two pullbacks of the trivialization
along `f, g : W ⟶ U`: an actual equivariant automorphism of the trivial torsor
`G ×_X W ⟶ W`. -/
def transAut (f g : W ⟶ U) : G.overObj ⊗ W ⟶ G.overObj ⊗ W := φ.pull f ≫ φ.pullInv g

@[reassoc (attr := simp)] lemma transAut_snd (f g : W ⟶ U) :
    φ.transAut f g ≫ snd _ _ = snd _ _ := by simp [transAut]

/-- **The translation parameter of the comparison automorphism.** -/
def transSec (f g : W ⟶ U) : W ⟶ G.overObj :=
  zeroSection G W ≫ φ.transAut f g ≫ fst _ _

/-- The comparison automorphism is equivariant. -/
theorem transAut_equivariant (f g : W ⟶ U) :
    IsEquivariant (T := G.overObj) μ[G.overObj] (φ.transAut f g) := by
  have h₁ := φ.pull_equivariant f
  have h₂ : IsEquivariantMap (actProd G T.act W) (actTriv G W) (φ.pullInv g) :=
    IsEquivariantMap.inv (φ.pull_pullInv g) (φ.pullInv_pull g) (φ.pull_equivariant g)
  have := IsEquivariantMap.comp h₁ h₂
  rw [IsEquivariant, actProd_mul]
  exact this

/-- **The comparison automorphism is the translation by its parameter** — the
actual content of "automorphisms of the trivial additive torsor are
translations". -/
theorem transAut_eq_transl (f g : W ⟶ U) :
    φ.transAut f g = transl G (φ.transSec f g) :=
  eq_transl_of_equivariant _ (φ.transAut_snd f g) (φ.transAut_equivariant f g)

/-- Composing comparison automorphisms. -/
@[reassoc] lemma transAut_comp (f g h : W ⟶ U) :
    φ.transAut f g ≫ φ.transAut g h = φ.transAut f h := by
  rw [transAut, transAut, transAut, Category.assoc, φ.pullInv_pull_assoc]

/-- The comparison of a trivialization with itself is the identity. -/
@[simp] lemma transAut_self (f : W ⟶ U) : φ.transAut f f = 𝟙 _ := φ.pull_pullInv f

@[simp] lemma transSec_self (f : W ⟶ U) : φ.transSec f f = 1 := by
  rw [transSec, transAut_self]
  simp [zeroSection]

/-- **The transition sections add along a chain of three trivializations.** -/
theorem transSec_mul (f g h : W ⟶ U) :
    φ.transSec f h = (φ.transSec f g) * (φ.transSec g h) := by
  refine transl_injective (G := G) ?_
  rw [← transl_comp, ← transAut_eq_transl, ← transAut_eq_transl, ← transAut_eq_transl,
    transAut_comp]

/-- **Naturality of the transition section** under a change of the ambient
object. -/
theorem transSec_natural {W' : Over X} (h : W' ⟶ W) (f g : W ⟶ U) :
    h ≫ φ.transSec f g = φ.transSec (h ≫ f) (h ≫ g) := by
  have hnat : pullMap G.overObj h ≫ φ.transAut f g
      = φ.transAut (h ≫ f) (h ≫ g) ≫ pullMap G.overObj h := by
    rw [transAut, transAut, ← Category.assoc, pull_naturality, Category.assoc,
      pullInv_naturality, ← Category.assoc]
  rw [transSec, transSec, ← Category.assoc, ← zeroSection_pullMap, Category.assoc,
    ← Category.assoc (pullMap G.overObj h), hnat]
  simp

/-! ## 4. The Čech class of a trivialized torsor -/

/-- **The transition cocycle of a trivialized torsor**: the actual morphism
`a : U ×_X U ⟶ G` measuring the difference of the two pullbacks of the
trivialization to the double overlap. -/
def transition : U ⊗ U ⟶ G.overObj := φ.transSec (fst U U) (snd U U)

/-- **The transition cocycle satisfies the Čech cocycle identity**
`a₁₃ = a₁₂ + a₂₃`. -/
theorem isCocycle_transition : IsCocycle U G φ.transition := by
  have e₁ : p₁₂ U ≫ φ.transition = φ.transSec (pr₁ U) (pr₂ U) := by
    rw [transition, transSec_natural, p₁₂_fst, p₁₂_snd]
  have e₂ : p₂₃ U ≫ φ.transition = φ.transSec (pr₂ U) (pr₃ U) := by
    rw [transition, transSec_natural, p₂₃_fst, p₂₃_snd]
  have e₃ : p₁₃ U ≫ φ.transition = φ.transSec (pr₁ U) (pr₃ U) := by
    rw [transition, transSec_natural, p₁₃_fst, p₁₃_snd]
  rw [IsCocycle, e₁, e₂, e₃]
  exact φ.transSec_mul (pr₁ U) (pr₂ U) (pr₃ U)

/-- **The Čech `1`-cocycle of a trivialized torsor.** -/
def cocycle : Cech1CocycleGa U G :=
  Cech1CocycleGa.mk' φ.transition φ.isCocycle_transition

@[simp] lemma cocycle_a : φ.cocycle.a = φ.transition := rfl

/-- **The Čech class of a trivialized torsor** in `Ȟ¹(c, G)`. -/
def cechClass : CechH1 U G := CechGa.cechClass U G φ.cocycle

/-! ## 5. Changing the trivialization -/

@[reassoc] lemma pullMap_transl {W : Over X} (b : U ⟶ G.overObj) (f : W ⟶ U) :
    pullMap G.overObj f ≫ transl G b = transl G (f ≫ b) ≫ pullMap G.overObj f := by
  refine hom_ext _ _ ?_ ?_ <;> simp [transl, MonObj.comp_mul]

/-- **Changing a trivialization by a `0`-cochain** `b : U ⟶ G`: the trivialization
obtained by translating the trivial torsor by `b` before applying `φ`. -/
def twist (b : U ⟶ G.overObj) : Trivialization T U where
  hom := transl G b ≫ φ.hom
  inv := φ.inv ≫ transl G b⁻¹
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc φ.hom, φ.hom_inv_id, Category.id_comp,
      transl_comp, mul_inv_cancel, transl_one]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (transl G b⁻¹), transl_comp, inv_mul_cancel,
      transl_one, Category.id_comp, φ.inv_hom_id]
  homOver := by rw [Category.assoc, φ.homOver, transl_snd]
  equivariant := by
    refine IsEquivariantMap.comp ?_ φ.equivariant
    have h := isEquivariant_transl (G := G) b
    rw [IsEquivariant, actProd_mul] at h
    exact h

@[simp] lemma twist_hom (b : U ⟶ G.overObj) : (φ.twist b).hom = transl G b ≫ φ.hom := rfl
@[simp] lemma twist_inv (b : U ⟶ G.overObj) : (φ.twist b).inv = φ.inv ≫ transl G b⁻¹ := rfl

variable {W : Over X}

lemma pull_twist (b : U ⟶ G.overObj) (f : W ⟶ U) :
    (φ.twist b).pull f = transl G (f ≫ b) ≫ φ.pull f := by
  refine hom_ext _ _ ?_ ?_ <;> simp [pullMap_transl_assoc]

lemma pullInv_twist (b : U ⟶ G.overObj) (f : W ⟶ U) :
    (φ.twist b).pullInv f = φ.pullInv f ≫ transl G (f ≫ b)⁻¹ := by
  refine hom_ext _ _ ?_ ?_ <;>
    simp [pullInv, transl, MonObj.comp_mul, GrpObj.comp_inv]

/-- **The transition section of a twisted trivialization.** -/
theorem transSec_twist (b : U ⟶ G.overObj) (f g : W ⟶ U) :
    (φ.twist b).transSec f g = (f ≫ b) * φ.transSec f g * (g ≫ b)⁻¹ := by
  refine transl_injective (G := G) ?_
  rw [← transAut_eq_transl, transAut, pull_twist, pullInv_twist, Category.assoc,
    ← Category.assoc (φ.pull f), ← transAut, transAut_eq_transl, ← Category.assoc,
    transl_comp, transl_comp]

/-- **Changing the trivialization changes the transition cocycle by exactly a
coboundary**: with the orientation conventions of the Čech module,
`a(φ.twist b) = a(φ) − δb`. -/
theorem transition_twist (b : U ⟶ G.overObj) :
    (φ.twist b).transition = φ.transition * (deltaHom U G b)⁻¹ := by
  rw [transition, transSec_twist, transition, deltaHom, div_eq_mul_inv, mul_inv,
    inv_inv]
  simp only [mul_comm, mul_assoc, mul_left_comm]

/-- **The Čech class of a trivialized torsor does not depend on the chosen
trivialization.** -/
theorem cechClass_twist (b : U ⟶ G.overObj) : (φ.twist b).cechClass = φ.cechClass := by
  rw [cechClass, cechClass]
  refine (cechClass_eq_iff _ _).2 ⟨b, ?_⟩
  rw [cocycle_a, cocycle_a, transition_twist, div_eq_mul_inv, mul_inv, inv_inv,
    ← mul_assoc, mul_inv_cancel, one_mul]

end Trivialization

/-! ## 6. Every torsor is trivialized over its own total space

Mazur–Messing I §2 (and Messing, LNM 264, Ch. I): a torsor `T ⟶ X` becomes
trivial after the base change along its own projection, the trivialization being
the torsor comparison itself.  Since the projection of a torsor under an fppf
group scheme is an fppf cover, this produces a Čech class for that cover without
any further hypothesis. -/

namespace GaTorsor

variable (T : GaTorsor G)

@[reassoc (attr := simp)] lemma compare_fst : T.compare ≫ fst _ _ = T.act := lift_fst _ _

@[reassoc (attr := simp)] lemma compare_snd : T.compare ≫ snd _ _ = snd _ _ := lift_snd _ _

/-- **The tautological trivialization** of a torsor over its own total space:
the torsor comparison `G ×_X T ⟶ T ×_X T`, `(g, t) ↦ (g · t, t)`, is an actual
equivariant isomorphism over `T`. -/
def selfTrivialization : Trivialization T T.carrier where
  hom := T.compare
  inv := inv T.compare
  hom_inv_id := IsIso.hom_inv_id _
  inv_hom_id := IsIso.inv_hom_id _
  homOver := compare_snd T
  equivariant := by
    refine hom_ext _ _ ?_ ?_
    · have h : lift (fst G.overObj (G.overObj ⊗ T.carrier)) (snd _ _ ≫ T.compare)
          ≫ lift (fst _ _) (snd _ _ ≫ fst T.carrier T.carrier)
          = lift (fst _ _) (snd _ _ ≫ T.act) := by
        refine hom_ext _ _ ?_ ?_ <;> simp
      rw [Category.assoc, actProd_fst, ← Category.assoc, h, Category.assoc,
        compare_fst, T.mul_act]
    · simp

@[simp] lemma selfTrivialization_hom : (selfTrivialization T).hom = T.compare := rfl

/-- **The canonical Čech class of a torsor**, for the cover given by its own
projection: the class in `Ȟ¹(T ⟶ X, G)` of the transition cocycle of the
tautological trivialization.  This is the class attached to a torsor in
Mazur–Messing I §2; no cover other than the torsor itself is needed to define
it. -/
def canonicalCechClass : CechH1 T.carrier G := (selfTrivialization T).cechClass

/-- **The identity trivialization of the trivial torsor** over any cover `U`. -/
def idTrivialization (U : Over X) : Trivialization (GaTorsor.trivial G) U where
  hom := 𝟙 _
  inv := 𝟙 _
  hom_inv_id := Category.comp_id _
  inv_hom_id := Category.comp_id _
  homOver := Category.id_comp _
  equivariant := by
    rw [IsEquivariant]
    show IsEquivariantMap (actTriv G U) (actProd G μ[G.overObj] U) (𝟙 _)
    rw [actProd_mul]
    exact isEquivariantMap_id _

/-- **The trivial torsor has vanishing Čech class**, for any cover and the
identity trivialization: its transition cocycle is the constant `0`. -/
@[simp] theorem transition_idTrivialization (U : Over X) :
    (idTrivialization (G := G) U).transition = 1 := by
  have h : ∀ {W : Over X} (f g : W ⟶ U),
      (idTrivialization (G := G) U).transAut f g = 𝟙 _ := by
    intro W f g
    refine hom_ext _ _ ?_ ?_
    · simp only [Trivialization.transAut, Trivialization.pull, Trivialization.pullInv,
        idTrivialization, pullMap, Category.assoc, Category.id_comp, lift_fst]
      exact lift_fst _ _
    · simp [Trivialization.transAut, Trivialization.pull, Trivialization.pullInv,
        idTrivialization, pullMap]
  rw [Trivialization.transition, Trivialization.transSec, h]
  simp [zeroSection]

theorem cechClass_idTrivialization (U : Over X) :
    (idTrivialization (G := G) U).cechClass = 0 := by
  rw [Trivialization.cechClass, CechGa.cechClass]
  refine (QuotientAddGroup.eq_zero_iff _).2 ?_
  refine ⟨Additive.ofMul (1 : U ⟶ G.overObj), ?_⟩
  refine Cech1CocycleGa.ext' ?_
  show deltaHom U G 1 = _
  rw [Trivialization.cocycle_a, transition_idTrivialization, deltaHom]
  simp

end GaTorsor

end CechGa
end VasiuICM

end
