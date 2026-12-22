import RequestProject.Verified.FlatModuleDescent

/-!
# Effectivity of fpqc descent for affine schemes over an affine base

`RequestProject/Verified/FlatModuleDescent.lean` proves effective flat descent
for modules and for commutative algebras.  This file records the immediate
scheme-theoretic payoff: **an fpqc descent datum on an affine scheme over an
affine base is effective**, and the descended object is an actual affine scheme
whose base change along the cover is the given one (Stacks 0244/023M).

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2 (the universal vector extension of an
  abelian scheme, whose contracted-product construction is what needs effective
  descent downstream).
* Mazur–Messing, LNM 370, Ch. I; Messing, LNM 264, Ch. I — the contracted
  product `E ×^K V` of a vector extension by a vector group.
* Stacks project, tags 023M ("descent of modules"), 0244 ("descent data for
  schemes over schemes") and 0246 ("descending affineness"): the general
  statement over a *non-affine* base additionally requires gluing the local
  descended affine pieces, which is **not** proved here.

## Main declarations

* `VasiuICM.FlatDescent.coverHom` — the affine fpqc cover `Spec S ⟶ Spec R`.
* `VasiuICM.FlatDescent.AlgebraDescentDatum.descendedScheme` — the descended
  affine scheme `Spec (descAlg)` over `Spec R`.
* `VasiuICM.FlatDescent.AlgebraDescentDatum.descendedHom_isAffineHom` — its
  structure morphism is an affine morphism.
* `VasiuICM.FlatDescent.AlgebraDescentDatum.baseChangeIso` — the actual
  base-change isomorphism `Spec S ×_{Spec R} descendedScheme ≅ Spec C`.
* `VasiuICM.FlatDescent.AlgebraDescentDatum.baseChangeIso_inv_fst` — that
  isomorphism is an isomorphism *over* `Spec S`.

The honest remaining gap towards a general effective affine fpqc descent theorem
over an arbitrary base scheme is the gluing of these local descended affine
schemes over an affine open cover of the base; see `MATHLIB_GAPS.md`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

noncomputable section

namespace VasiuICM.FlatDescent

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The affine cover `Spec S ⟶ Spec R` along which descent takes place. -/
def coverHom : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- The cover is an affine morphism. -/
instance : IsAffineHom (coverHom R S) := by unfold coverHom; infer_instance

variable {C : Type u} [CommRing C] [Algebra R C] [Algebra S C] [IsScalarTower R S C]

variable {R S}

namespace AlgebraDescentDatum

variable (D : AlgebraDescentDatum R S C)

/-- **The descended affine scheme** `Spec (descAlg)`, where `descAlg` is the
equalizer `{c : C | γ c = 1 ⊗ₜ c}` of the descent datum. -/
def descendedScheme : Scheme.{u} := Spec (CommRingCat.of D.descAlg)

/-- The structure morphism of the descended scheme. -/
def descendedHom : D.descendedScheme ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R D.descAlg))

/-- The descended scheme is affine over the base. -/
instance descendedHom_isAffineHom : IsAffineHom D.descendedHom := by
  unfold descendedHom descendedScheme
  infer_instance

variable [Module.Flat R S]

/-- **Effectivity of the descent datum, over an affine base.**

The base change of the descended affine scheme along the cover `Spec S ⟶ Spec R`
is canonically isomorphic to the given affine `S`-scheme `Spec C`.  This is an
actual isomorphism, not an existential statement. -/
def baseChangeIso :
    pullback (coverHom R S) D.descendedHom ≅ Spec (CommRingCat.of C) :=
  (AlgebraicGeometry.pullbackSpecIso R S D.descAlg).trans
    (Scheme.Spec.mapIso (D.algEquiv.toRingEquiv.toCommRingCatIso).symm.op)

/-- The base-change isomorphism is an isomorphism **over `Spec S`**: it carries
the first projection of the fibre product to the structure morphism of `Spec C`
over `Spec S`. -/
lemma baseChangeIso_inv_fst :
    D.baseChangeIso.inv ≫ pullback.fst (coverHom R S) D.descendedHom
      = Spec.map (CommRingCat.ofHom (algebraMap S C)) := by
  simp only [baseChangeIso, coverHom, descendedHom, Iso.trans_inv, Category.assoc,
    Functor.mapIso_inv, Scheme.Spec_map]
  rw [AlgebraicGeometry.pullbackSpecIso_inv_fst', ← Spec.map_comp]
  congr 1
  ext s
  simpa using! D.algEquiv.commutes s

end AlgebraDescentDatum

end VasiuICM.FlatDescent

end
