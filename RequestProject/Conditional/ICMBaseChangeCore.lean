import RequestProject.Conditional.IntegralCanonicalModelGeometry
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Base change of arithmetic models: generic fibres, identifications, and stability

## The source clauses formalized here

All references are to `Va3_src/Va3_2003.tex` (Vasiu, *Integral canonical models of Shimura
varieties of preabelian type*).

* **[Va3, 3.2.3.3]** — "Let `i_O : O ↪ O₁` be a faithfully flat inclusion of discrete
  valuation rings, with `O₁` having also `e` as its index of ramification.  We have: 1) A
  scheme `Y` over `O` has the WEP or the SEP iff `Y_{O₁}` has it.  2) If moreover `O` is a
  henselian local ring and if `i_O` is formally étale, then a scheme `Y` over `O` has the EP
  (or QEP) iff `Y_{O₁}` has it.  3) If `i_O` has index of ramification 1, then a scheme `Y`
  over `O` has the REP iff `Y_{O₁}` has the REP."  Its proof: "We just need to check that the
  class of schemes involved in the definition of these extension properties is stable under
  pull backs via `i_O` and that any `O₁`-scheme belonging to such given class, as an
  `O`-scheme also belongs to the given class."
* **[Va3, 3.2.2.3 A) 2)]** — "`Y_{O₁}` is a healthy regular scheme", for `O ↪ O₁` of index of
  ramification one between DVRs with `O` henselian.
* **[Va3, 3.2.3 1)]** — an integral model of `Sh_H(G,X)` over `O` is a faithfully flat scheme
  `𝓜` over `O` together with an isomorphism `𝓜_L ≅ Sh_H(G,X)_L`; base changing the model
  along `O → O₁` must base change this identification.
* **[Va3, 3.2.13]**, **[Va3, 3.2.13.1]** — descent of integral models along an étale DVR
  extension `O_(v) → O_(v')` and its variants "when we work with an arbitrary DVR `O`
  faithfully flat over `O_(v)`".

This file is the *geometric core* of the base-change round: it contains no extension property
and no external boundary at all.  Everything here is an actual theorem about actual schemes.

## Main definitions

* `ArithmeticBaseMap O O'` — an actual morphism of arithmetic bases: the actual scheme
  morphism `Spec O' ⟶ Spec O`, the actual scheme morphism `Spec K' ⟶ Spec K` on generic
  points (`K = Frac O`, `K' = Frac O'`), and the actual commutativity of the square.  This is
  Vasiu's `i_O : O ↪ O₁` together with the induced map of fields of fractions.
* `ArithmeticBaseMap.ofAlgebra` — the actual such datum attached to an actual ring extension
  `O → O'` with compatible fraction fields.
* `IsCartesian B` — the actual statement that `Spec K' = Spec O' ×_{Spec O} Spec K`, i.e.
  `K' = O' ⊗_O K`.  This holds for every faithfully flat local extension of DVRs of finite
  ramification index and is exactly what is needed to compare generic fibres taken over `O`
  with generic fibres taken over `O'`.
* `baseChangeModel B f`, `baseChangeStruct B f` — the actual base change `𝓜_{O'}` of an actual
  model `f : 𝓜 ⟶ Spec O`, with its actual structure morphism to `Spec O'`.

## Main theorems

* `genericFibreBaseChangeIso` — **§1 of the round, [Va3, 3.2.3 1)]**: the actual canonical
  isomorphism `(𝓜 ×_O O')_{K'} ≅ 𝓜_K ×_K K'`, together with the actual compatibilities with
  both projections.  Only the commutativity of the base square is used.
* `baseChangeGenericIso` — **§2 of the round**: an actual generic-fibre identification
  `𝓜_K ≅ X` base changes to an actual generic-fibre identification `(𝓜_{O'})_{K'} ≅ X_{K'}`,
  with no new identification datum.
* `baseChange_smooth`, `baseChange_etale`, `baseChange_surjective`, `baseChange_flat`,
  `baseChange_isOpenImmersion`, `baseChange_isClosedImmersion` — **§3 of the round**: the
  stability statements, each an application of Mathlib's actual base-change stability.
* `genericFibreOverBase` — under `IsCartesian`, the actual isomorphism `Y_{K'} ≅ Y_K` between
  the generic fibre of an `O'`-scheme taken over `O'` and its generic fibre taken over `O`.
  This is the geometric content of the "trivial part" of the proof of [Va3, 3.2.3.3].
-/

namespace VasiuICM.ICMBaseChange

open AlgebraicGeometry CategoryTheory Limits VasiuICM.ICMGeometry

universe u

/-! ## 1. Actual morphisms of arithmetic bases -/

/-- **An actual morphism of arithmetic bases** — Vasiu's faithfully flat inclusion
`i_O : O ↪ O₁` of [Va3, 3.2.3.3] together with the induced inclusion `L ↪ L₁` of fields of
fractions, recorded as actual scheme morphisms and an actual commuting square.

No property (flatness, étaleness, ramification index) is built in: the individual source
statements attach their own hypotheses to `baseMap`, which is an actual scheme morphism and so
can carry Mathlib's actual `Flat`, `Etale`, `FormallyUnramified`, … -/
structure ArithmeticBaseMap (O O' : Type u) [CommRing O] [CommRing O'] where
  /-- The actual morphism `Spec O' ⟶ Spec O` of arithmetic bases. -/
  baseMap : baseScheme O' ⟶ baseScheme O
  /-- The actual morphism `Spec K' ⟶ Spec K` on generic points, `K = Frac O`,
  `K' = Frac O'`. -/
  genericMap : genericBase O' ⟶ genericBase O
  /-- The actual commutativity of the square of arithmetic bases. -/
  compat : genericInclusion O' ≫ baseMap = genericMap ≫ genericInclusion O

namespace ArithmeticBaseMap

variable {O O' O'' : Type u} [CommRing O] [CommRing O'] [CommRing O'']

@[reassoc]
theorem compat' (B : ArithmeticBaseMap O O') :
    genericInclusion O' ≫ B.baseMap = B.genericMap ≫ genericInclusion O := B.compat

/-- The identity morphism of arithmetic bases. -/
noncomputable def id (O : Type u) [CommRing O] : ArithmeticBaseMap O O where
  baseMap := 𝟙 _
  genericMap := 𝟙 _
  compat := by simp

/-- Composition of actual morphisms of arithmetic bases: a tower `O → O' → O''`. -/
noncomputable def comp (B : ArithmeticBaseMap O O') (B' : ArithmeticBaseMap O' O'') :
    ArithmeticBaseMap O O'' where
  baseMap := B'.baseMap ≫ B.baseMap
  genericMap := B'.genericMap ≫ B.genericMap
  compat := by rw [← Category.assoc, B'.compat, Category.assoc, B.compat, Category.assoc]

/-- **The actual morphism of arithmetic bases attached to an actual ring extension.**

Given actual algebra structures making `O → O' → K'` and `O → K → K'` the same ring map (the
two `IsScalarTower` hypotheses), the induced scheme morphisms form an actual commuting square.
This is exactly Vasiu's `i_O : O ↪ O₁` of [Va3, 3.2.3.3] with its induced map on fields of
fractions. -/
noncomputable def ofAlgebra (O O' : Type u) [CommRing O] [CommRing O'] [Algebra O O']
    [Algebra (FractionRing O) (FractionRing O')]
    [IsScalarTower O O' (FractionRing O')]
    [IsScalarTower O (FractionRing O) (FractionRing O')] : ArithmeticBaseMap O O' where
  baseMap := Spec.map (CommRingCat.ofHom (algebraMap O O'))
  genericMap := Spec.map (CommRingCat.ofHom (algebraMap (FractionRing O) (FractionRing O')))
  compat := by
    rw [genericInclusion, genericInclusion, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact ((IsScalarTower.algebraMap_apply O O' (FractionRing O') x).symm.trans
      (IsScalarTower.algebraMap_apply O (FractionRing O) (FractionRing O') x))

end ArithmeticBaseMap

variable {O O' : Type u} [CommRing O] [CommRing O']

/-- **The base square is cartesian**: `Spec K'` is the actual fibre product
`Spec O' ×_{Spec O} Spec K`, i.e. `K' = O' ⊗_O K`.

This holds for every localization and for every faithfully flat extension of discrete
valuation rings of finite ramification index (the source's situation in [Va3, 3.2.3.3]),
and it is exactly what is needed to compare the generic fibre of an `O'`-scheme taken over
`O'` with its generic fibre taken over `O` (`genericFibreOverBase`). -/
def IsCartesian (B : ArithmeticBaseMap O O') : Prop :=
  IsPullback (genericInclusion O') B.genericMap B.baseMap (genericInclusion O)

theorem isCartesian_id (O : Type u) [CommRing O] :
    IsCartesian (ArithmeticBaseMap.id O) := by
  show IsPullback (genericInclusion O) (𝟙 _) (𝟙 _) (genericInclusion O)
  exact IsPullback.of_vert_isIso ⟨by simp⟩

/-! ## 2. The actual base change of a model -/

variable (B : ArithmeticBaseMap O O') {M X : Scheme.{u}}

/-- **The actual base change `𝓜_{O'} := 𝓜 ×_{Spec O} Spec O'`** of an actual model
`f : 𝓜 ⟶ Spec O` ([Va3, 3.2.3.3]: `Y_{O₁}`). -/
noncomputable def baseChangeModel (f : M ⟶ baseScheme O) : Scheme.{u} := pullback f B.baseMap

/-- The actual structure morphism `𝓜_{O'} ⟶ Spec O'` of the base changed model. -/
noncomputable def baseChangeStruct (f : M ⟶ baseScheme O) :
    baseChangeModel B f ⟶ baseScheme O' := pullback.snd f B.baseMap

/-- The actual projection `𝓜_{O'} ⟶ 𝓜`. -/
noncomputable def baseChangeProj (f : M ⟶ baseScheme O) : baseChangeModel B f ⟶ M :=
  pullback.fst f B.baseMap

@[reassoc]
theorem baseChange_condition (f : M ⟶ baseScheme O) :
    baseChangeProj B f ≫ f = baseChangeStruct B f ≫ B.baseMap := pullback.condition

/-- Two morphisms into the base changed model agree as soon as they agree after both
projections. -/
@[ext]
theorem baseChange_hom_ext {f : M ⟶ baseScheme O} {T : Scheme.{u}}
    {a b : T ⟶ baseChangeModel B f} (h₁ : a ≫ baseChangeProj B f = b ≫ baseChangeProj B f)
    (h₂ : a ≫ baseChangeStruct B f = b ≫ baseChangeStruct B f) : a = b :=
  pullback.hom_ext h₁ h₂

/-- The actual universal property of the base changed model: an actual `O`-morphism to `𝓜`
together with an actual `O'`-structure on the source defines an actual `O'`-morphism to
`𝓜_{O'}`. -/
noncomputable def baseChangeLift {f : M ⟶ baseScheme O} {T : Scheme.{u}} (a : T ⟶ M)
    (b : T ⟶ baseScheme O') (h : a ≫ f = b ≫ B.baseMap) : T ⟶ baseChangeModel B f :=
  pullback.lift a b h

@[reassoc (attr := simp)]
theorem baseChangeLift_proj {f : M ⟶ baseScheme O} {T : Scheme.{u}} (a : T ⟶ M)
    (b : T ⟶ baseScheme O') (h : a ≫ f = b ≫ B.baseMap) :
    baseChangeLift B a b h ≫ baseChangeProj B f = a := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem baseChangeLift_struct {f : M ⟶ baseScheme O} {T : Scheme.{u}} (a : T ⟶ M)
    (b : T ⟶ baseScheme O') (h : a ≫ f = b ≫ B.baseMap) :
    baseChangeLift B a b h ≫ baseChangeStruct B f = b := pullback.lift_snd _ _ _

/-! ### Base change of morphisms of `O`-schemes -/

section BaseChangeMap

variable {N P : Scheme.{u}}

/-- **The base change of an actual morphism of `O`-schemes** `v : 𝓜 ⟶ 𝓝` over `Spec O`, e.g.
of a finite-level projection `𝓜 ⟶ 𝓜/H` or of a transition morphism `𝓜/H₁ ⟶ 𝓜/H₂` of
[Va3, 3.2.3 2)], or of the normalization morphism `ν : 𝓝 ⟶ 𝓜` of [Va3, proof of Prop.
3.4.1]. -/
noncomputable def baseChangeMap {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    (v : M ⟶ N) (hv : v ≫ fN = fM) : baseChangeModel B fM ⟶ baseChangeModel B fN :=
  baseChangeLift B (baseChangeProj B fM ≫ v) (baseChangeStruct B fM)
    (by rw [Category.assoc, hv]; exact baseChange_condition B fM)

@[reassoc (attr := simp)]
theorem baseChangeMap_proj {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    (v : M ⟶ N) (hv : v ≫ fN = fM) :
    baseChangeMap B v hv ≫ baseChangeProj B fN = baseChangeProj B fM ≫ v :=
  baseChangeLift_proj _ _ _ _

@[reassoc (attr := simp)]
theorem baseChangeMap_struct {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    (v : M ⟶ N) (hv : v ≫ fN = fM) :
    baseChangeMap B v hv ≫ baseChangeStruct B fN = baseChangeStruct B fM :=
  baseChangeLift_struct _ _ _ _

@[simp]
theorem baseChangeMap_id (fM : M ⟶ baseScheme O) :
    baseChangeMap B (𝟙 M) (Category.id_comp fM) = 𝟙 (baseChangeModel B fM) := by
  refine baseChange_hom_ext B ?_ ?_ <;> simp

/-- Base change of morphisms of `O`-schemes is actually functorial. -/
@[reassoc]
theorem baseChangeMap_comp {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    {fP : P ⟶ baseScheme O} (v : M ⟶ N) (hv : v ≫ fN = fM) (w : N ⟶ P) (hw : w ≫ fP = fN) :
    baseChangeMap B v hv ≫ baseChangeMap B w hw =
      baseChangeMap B (v ≫ w) (by rw [Category.assoc, hw, hv]) := by
  refine baseChange_hom_ext B ?_ ?_ <;> simp

/-- **Triangles of `O`-morphisms base change**: this is what makes the transition morphisms of
the finite-level tower of [Va3, 3.2.3 2)], and the factorizations of [Va3, 3.4.1], compatible
with the base change of [Va3, 3.2.3.3]. -/
theorem baseChangeMap_triangle {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    {fP : P ⟶ baseScheme O} (v : M ⟶ N) (hv : v ≫ fN = fM) (w : N ⟶ P) (hw : w ≫ fP = fN)
    (x : M ⟶ P) (hx : x ≫ fP = fM) (h : v ≫ w = x) :
    baseChangeMap B v hv ≫ baseChangeMap B w hw = baseChangeMap B x hx := by
  subst h
  exact baseChangeMap_comp B v hv w hw

/-- **The base change of a morphism of `O`-schemes sits in an actual pullback square** over
the base change of its target: `𝓜_{O'} = 𝓜 ×_𝓝 𝓝_{O'}`.  This is the geometric statement
behind every compatibility of the base change of [Va3, 3.2.3.3] with a morphism over
`Spec O`. -/
theorem isPullback_baseChangeMap {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    (v : M ⟶ N) (hv : v ≫ fN = fM) :
    IsPullback (baseChangeProj B fM) (baseChangeMap B v hv) v (baseChangeProj B fN) := by
  have hbot : IsPullback (baseChangeProj B fN) (baseChangeStruct B fN) fN B.baseMap :=
    IsPullback.of_hasPullback _ _
  have htot : IsPullback (baseChangeProj B fM)
      (baseChangeMap B v hv ≫ baseChangeStruct B fN) (v ≫ fN) B.baseMap := by
    have h := IsPullback.of_hasPullback fM B.baseMap
    rwa [show baseChangeMap B v hv ≫ baseChangeStruct B fN = baseChangeStruct B fM from
      baseChangeMap_struct B v hv, hv]
  exact IsPullback.of_bot htot (baseChangeMap_proj B v hv).symm hbot

end BaseChangeMap

/-! ## 3. Stability of the standard properties under base change ([Va3, 3.2.3 1), 2)])

These are *not* restated as source predicates: each is Mathlib's actual base-change stability
for the actual morphism property. -/

section Stability

variable (f : M ⟶ baseScheme O)

/-- **Smoothness ascends** ([Va3, 3.2.3 2), 6)]: an integral canonical model is smooth). -/
theorem baseChange_smooth (hf : Smooth f) : Smooth (baseChangeStruct B f) := by
  haveI := hf; exact inferInstanceAs (Smooth (pullback.snd f B.baseMap))

/-- **Surjectivity ascends**: with flatness this is the "faithfully flat" of
[Va3, 3.2.3 1)]. -/
theorem baseChange_surjective (hf : Surjective f) : Surjective (baseChangeStruct B f) := by
  haveI := hf; exact inferInstanceAs (Surjective (pullback.snd f B.baseMap))

/-- **Flatness ascends** ([Va3, 3.2.3 1)]). -/
theorem baseChange_flat (hf : Flat f) : Flat (baseChangeStruct B f) := by
  haveI := hf; exact inferInstanceAs (Flat (pullback.snd f B.baseMap))

/-- **Étaleness ascends** ([Va3, 3.2.3 2)]: the transition morphisms of a smooth integral
model are finite étale). -/
theorem baseChange_etale (hf : Etale f) : Etale (baseChangeStruct B f) := by
  haveI := hf; exact inferInstanceAs (Etale (pullback.snd f B.baseMap))

/-- **Open immersions ascend** ([Va3, 3.2.1 1)]: extensible pairs are given by open
subschemes). -/
theorem baseChange_isOpenImmersion (hf : IsOpenImmersion f) :
    IsOpenImmersion (baseChangeStruct B f) := by
  haveI := hf; exact inferInstanceAs (IsOpenImmersion (pullback.snd f B.baseMap))

/-- **Closed immersions ascend** ([Va3, 3.2.3.1 5)]: Zariski closures of closed subschemes of
the generic fibre). -/
theorem baseChange_isClosedImmersion (hf : IsClosedImmersion f) :
    IsClosedImmersion (baseChangeStruct B f) := by
  haveI := hf; exact inferInstanceAs (IsClosedImmersion (pullback.snd f B.baseMap))

/-- **Finiteness ascends** ([Va3, 3.2.3 2)]). -/
theorem baseChange_isFinite (hf : IsFinite f) : IsFinite (baseChangeStruct B f) := by
  haveI := hf; exact inferInstanceAs (IsFinite (pullback.snd f B.baseMap))

end Stability

/-! ## 4. Base change of generic fibres — §1 of the round -/

/-- The actual morphism `(𝓜_{O'})_{K'} ⟶ 𝓜` obtained by forgetting both base changes. -/
noncomputable def bcToModel (f : M ⟶ baseScheme O) :
    genericFibre (baseChangeStruct B f) ⟶ M :=
  genericFibreProj (baseChangeStruct B f) ≫ baseChangeProj B f

/-- `(𝓜 ×_O O') ×_{O'} K'` is an actual fibre product `𝓜 ×_{Spec O} Spec K'`. -/
theorem isPullback_bc (f : M ⟶ baseScheme O) :
    IsPullback (bcToModel B f) (genericFibreStruct (baseChangeStruct B f)) f
      (genericInclusion O' ≫ B.baseMap) := by
  have h₁ : IsPullback (genericFibreProj (baseChangeStruct B f))
      (genericFibreStruct (baseChangeStruct B f)) (baseChangeStruct B f)
      (genericInclusion O') := IsPullback.of_hasPullback _ _
  have h₂ : IsPullback (baseChangeStruct B f) (baseChangeProj B f) B.baseMap f :=
    (IsPullback.of_hasPullback f B.baseMap).flip
  exact (h₁.flip.paste_vert h₂).flip

/-- `(𝓜 ×_O K) ×_K K'` is an actual fibre product `𝓜 ×_{Spec O} Spec K'`. -/
theorem isPullback_genericBaseChange (f : M ⟶ baseScheme O) :
    IsPullback (pullback.fst (genericFibreStruct f) B.genericMap ≫ genericFibreProj f)
      (pullback.snd (genericFibreStruct f) B.genericMap) f
      (B.genericMap ≫ genericInclusion O) := by
  have h₁ : IsPullback (pullback.snd (genericFibreStruct f) B.genericMap)
      (pullback.fst (genericFibreStruct f) B.genericMap) B.genericMap
      (genericFibreStruct f) := (IsPullback.of_hasPullback _ _).flip
  have h₂ : IsPullback (genericFibreStruct f) (genericFibreProj f) (genericInclusion O) f :=
    (IsPullback.of_hasPullback f (genericInclusion O)).flip
  exact (h₁.paste_vert h₂).flip

/-- **§1: the canonical comparison of generic fibres after base change.**

The actual isomorphism
`(𝓜 ×_{Spec O} Spec O')_{K'} ≅ 𝓜_K ×_{Spec K} Spec K'`
of actual schemes, for an actual model `f : 𝓜 ⟶ Spec O` and an actual morphism of arithmetic
bases.  It is *not* a new datum: both sides are actual fibre products of the same cospan
`𝓜 ⟶ Spec O ⟵ Spec K'`, by pullback pasting; only the commutativity of the base square is
used, no cartesianness and no hypothesis on `O → O'`.  This realizes the identification that
[Va3, 3.2.3 1)] uses implicitly whenever an integral model is base changed. -/
noncomputable def genericFibreBaseChangeIso (f : M ⟶ baseScheme O) :
    genericFibre (baseChangeStruct B f) ≅ pullback (genericFibreStruct f) B.genericMap := by
  have h := isPullback_bc B f
  rw [B.compat] at h
  exact h.isoIsPullback _ _ (isPullback_genericBaseChange B f)

@[reassoc (attr := simp)]
theorem genericFibreBaseChangeIso_hom_fst_proj (f : M ⟶ baseScheme O) :
    (genericFibreBaseChangeIso B f).hom ≫ pullback.fst (genericFibreStruct f) B.genericMap ≫
      genericFibreProj f = bcToModel B f := by
  have h := isPullback_bc B f
  rw [B.compat] at h
  exact IsPullback.isoIsPullback_hom_fst _ _ h (isPullback_genericBaseChange B f)

@[reassoc (attr := simp)]
theorem genericFibreBaseChangeIso_hom_snd (f : M ⟶ baseScheme O) :
    (genericFibreBaseChangeIso B f).hom ≫ pullback.snd (genericFibreStruct f) B.genericMap =
      genericFibreStruct (baseChangeStruct B f) := by
  have h := isPullback_bc B f
  rw [B.compat] at h
  exact IsPullback.isoIsPullback_hom_snd _ _ h (isPullback_genericBaseChange B f)

/-! ## 5. Base change of the generic-fibre identification — §2 of the round -/

/-- Transport of an actual base change along an actual isomorphism of the base changed
object: `𝓜_K ×_K K' ≅ X ×_K K'` for an actual isomorphism `e : 𝓜_K ≅ X` of `K`-schemes. -/
@[simps]
noncomputable def congrGenericBaseChange {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    (e : genericFibre f ≅ X) (he : e.hom ≫ xK = genericFibreStruct f) :
    pullback (genericFibreStruct f) B.genericMap ≅ pullback xK B.genericMap where
  hom := pullback.map _ _ _ _ e.hom (𝟙 _) (𝟙 _) (by simp [he]) (by simp)
  inv := pullback.map _ _ _ _ e.inv (𝟙 _) (𝟙 _)
    (by simp [← he, Iso.inv_hom_id_assoc]) (by simp)
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

/-- **§2: base change of the generic-fibre identification.**

An actual generic-fibre identification `e : 𝓜_K ≅ X` of [Va3, 3.2.3 1)] induces canonically
an actual generic-fibre identification `(𝓜_{O'})_{K'} ≅ X_{K'}` of the base changed model.
No new identification datum is introduced: it is the composite of the canonical comparison
`genericFibreBaseChangeIso` with the base change of `e`. -/
noncomputable def baseChangeGenericIso {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    (e : genericFibre f ≅ X) (he : e.hom ≫ xK = genericFibreStruct f) :
    genericFibre (baseChangeStruct B f) ≅ pullback xK B.genericMap :=
  genericFibreBaseChangeIso B f ≪≫ congrGenericBaseChange B e he

/-- The base changed identification is an actual isomorphism **of `K'`-schemes**: the clause
of [Va3, 3.2.3 1)] survives the base change. -/
theorem baseChangeGenericIso_over {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    (e : genericFibre f ≅ X) (he : e.hom ≫ xK = genericFibreStruct f) :
    (baseChangeGenericIso B e he).hom ≫ pullback.snd xK B.genericMap =
      genericFibreStruct (baseChangeStruct B f) := by
  simp [baseChangeGenericIso]

/-! ## 6. Generic fibres over `O'` versus generic fibres over `O` -/

/-- **The generic fibre of an `O'`-scheme, taken over `O'`, is its generic fibre taken over
`O`** — provided the base square is cartesian (`K' = O' ⊗_O K`).

This actual isomorphism is the geometric content of the sentence "any `O₁`-scheme belonging
to such given class, as an `O`-scheme also belongs to the given class" in the proof of
[Va3, 3.2.3.3]: it is what allows a test scheme over `O'` to be tested over `O`. -/
noncomputable def genericFibreOverBase (hB : IsCartesian B) {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O') : genericFibre fY ≅ genericFibre (fY ≫ B.baseMap) :=
  ((IsPullback.of_hasPullback fY (genericInclusion O')).paste_vert hB).isoIsPullback _ _
    (IsPullback.of_hasPullback (fY ≫ B.baseMap) (genericInclusion O))

@[reassoc (attr := simp)]
theorem genericFibreOverBase_hom_proj (hB : IsCartesian B) {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O') :
    (genericFibreOverBase B hB fY).hom ≫ genericFibreProj (fY ≫ B.baseMap) =
      genericFibreProj fY :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

@[reassoc (attr := simp)]
theorem genericFibreOverBase_hom_struct (hB : IsCartesian B) {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O') :
    (genericFibreOverBase B hB fY).hom ≫ genericFibreStruct (fY ≫ B.baseMap) =
      genericFibreStruct fY ≫ B.genericMap :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

@[reassoc (attr := simp)]
theorem genericFibreOverBase_inv_proj (hB : IsCartesian B) {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O') :
    (genericFibreOverBase B hB fY).inv ≫ genericFibreProj fY =
      genericFibreProj (fY ≫ B.baseMap) := by
  rw [← genericFibreOverBase_hom_proj B hB fY, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem genericFibreOverBase_inv_struct (hB : IsCartesian B) {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O') :
    (genericFibreOverBase B hB fY).inv ≫ genericFibreStruct fY ≫ B.genericMap =
      genericFibreStruct (fY ≫ B.baseMap) := by
  rw [← genericFibreOverBase_hom_struct B hB fY, Iso.inv_hom_id_assoc]

/-! ## 7. Actual constructors and extensionality for the two generic fibres

These give the actual universal properties in the form used by the extension-property
arguments: a morphism into `𝓜_K` is an actual `O`-morphism to `𝓜` plus an actual `K`-valued
structure map, and likewise for `(𝓜_{O'})_{K'}`. -/

/-- The actual universal property of the generic fibre `𝓜_K = 𝓜 ×_{Spec O} Spec K`. -/
noncomputable def genericFibreLift {f : M ⟶ baseScheme O} {T : Scheme.{u}} (a : T ⟶ M)
    (s : T ⟶ genericBase O) (h : a ≫ f = s ≫ genericInclusion O) : T ⟶ genericFibre f :=
  pullback.lift a s h

@[reassoc (attr := simp)]
theorem genericFibreLift_proj {f : M ⟶ baseScheme O} {T : Scheme.{u}} (a : T ⟶ M)
    (s : T ⟶ genericBase O) (h : a ≫ f = s ≫ genericInclusion O) :
    genericFibreLift a s h ≫ genericFibreProj f = a := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem genericFibreLift_struct {f : M ⟶ baseScheme O} {T : Scheme.{u}} (a : T ⟶ M)
    (s : T ⟶ genericBase O) (h : a ≫ f = s ≫ genericInclusion O) :
    genericFibreLift a s h ≫ genericFibreStruct f = s := pullback.lift_snd _ _ _

/-- The actual composite `(𝓜_{O'})_{K'} ⟶ 𝓜 ⟶ Spec O` factors through `Spec K'`. -/
@[reassoc]
theorem bcToModel_comp (f : M ⟶ baseScheme O) :
    bcToModel B f ≫ f =
      genericFibreStruct (baseChangeStruct B f) ≫ B.genericMap ≫ genericInclusion O := by
  rw [bcToModel, Category.assoc, baseChange_condition, ← Category.assoc,
    genericFibre_condition (baseChangeStruct B f), Category.assoc, B.compat]

/-- The actual universal property of the generic fibre of the base changed model. -/
noncomputable def bcGenericLift {f : M ⟶ baseScheme O} {T : Scheme.{u}} (a : T ⟶ M)
    (s : T ⟶ genericBase O') (h : a ≫ f = s ≫ genericInclusion O' ≫ B.baseMap) :
    T ⟶ genericFibre (baseChangeStruct B f) :=
  pullback.lift (baseChangeLift B a (s ≫ genericInclusion O') (by rw [h, Category.assoc])) s
    (by rw [baseChangeLift_struct])

@[reassoc (attr := simp)]
theorem bcGenericLift_toModel {f : M ⟶ baseScheme O} {T : Scheme.{u}} (a : T ⟶ M)
    (s : T ⟶ genericBase O') (h : a ≫ f = s ≫ genericInclusion O' ≫ B.baseMap) :
    bcGenericLift B a s h ≫ bcToModel B f = a := by
  rw [bcToModel, ← Category.assoc]
  rw [show bcGenericLift B a s h ≫ genericFibreProj (baseChangeStruct B f) =
    baseChangeLift B a (s ≫ genericInclusion O') (by rw [h, Category.assoc]) from
      pullback.lift_fst _ _ _]
  simp

@[reassoc (attr := simp)]
theorem bcGenericLift_struct {f : M ⟶ baseScheme O} {T : Scheme.{u}} (a : T ⟶ M)
    (s : T ⟶ genericBase O') (h : a ≫ f = s ≫ genericInclusion O' ≫ B.baseMap) :
    bcGenericLift B a s h ≫ genericFibreStruct (baseChangeStruct B f) = s :=
  pullback.lift_snd _ _ _

/-- **Extensionality for the generic fibre of a base changed model**: two morphisms into
`(𝓜_{O'})_{K'}` agree as soon as their `𝓜`-components and their `Spec K'`-components
agree. -/
theorem bcGeneric_hom_ext {f : M ⟶ baseScheme O} {T : Scheme.{u}}
    {a b : T ⟶ genericFibre (baseChangeStruct B f)}
    (h₁ : a ≫ bcToModel B f = b ≫ bcToModel B f)
    (h₂ : a ≫ genericFibreStruct (baseChangeStruct B f) =
      b ≫ genericFibreStruct (baseChangeStruct B f)) : a = b := by
  refine genericFibre_hom_ext ?_ h₂
  refine baseChange_hom_ext B ?_ ?_
  · simpa [bcToModel, Category.assoc] using! h₁
  · rw [Category.assoc, Category.assoc, genericFibre_condition (baseChangeStruct B f),
      ← Category.assoc, ← Category.assoc, h₂]

end VasiuICM.ICMBaseChange
