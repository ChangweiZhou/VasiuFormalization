import RequestProject.Concrete.AffineNormalization
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Scheme-level normalization of an arithmetic model in a generic object

## The source clause

* [Va3, 6.1.2] — the integral canonical model `𝓜₁` is "obtained by taking **the
  normalization of `𝓜_{O_(v₁)}` in the ring of fractions `𝓡` of
  `Sh_{H₁}(G₁,X₁)`"; moreover "`𝓜₁` is a pro-étale cover of an open closed
  subscheme of `𝓜_{O_(v₁)}`".
* [Va3, 3.2.15] — "`𝓜` is the normalization of the Zariski closure of
  `Sh_H(G,X)` in `𝓜₁ O_(v)`".
* [GST, ST.tex §8.2.3–§8.2.4] — "we can speak about the normalization `𝓝₁` of
  `𝓝` in (the ring of fractions of) `Sh(G_{1,ℚ},X₁)/H_{1p}`";
  "`𝓝` is the normalization of the Zariski closure of `Sh(G_ℚ,X)/H_p` in
  `𝓜_{O_(v)}`.  The morphism `𝓝 → 𝓜_{O_(v)}` of `O_(v)`-schemes is finite, cf.
  [Va3, proof of Prop. 3.4.1]";
  "the normalization of `𝓜_{O_(v₂)}` in `Sh(G_{2,ℚ},X₂)/H_{2p}` is (i) a
  pro-étale cover of an open closed subscheme of `𝓜_{O_(v₂)}` and (ii) an
  integral canonical model of `(G_{2,ℚ},X₂,X₂,v₂)`".

So a normalization datum consists of a **base model** `M`, a **generic object**
`𝒢` with a morphism `𝒢 → M` (in the source: the pro-finite morphism from the
finite-level Shimura variety to the generic fibre of the model, or the
inclusion of the ring of fractions), and the **normalization of `M` in `𝒢`**.
The distinction is preserved here: the datum carries `model` and `generic`
separately, and the normalization is a *definition* built from them, never a
field.

## What is actual, and what remains

Pinned Mathlib **does** have relative normalization of schemes
(`AlgebraicGeometry.Scheme.Hom.normalization`, Stacks 035H) for a qcqs
morphism, together with its integral structure morphism, its dominant map from
the source, its universal property, and its affine charts.  Consequently:

* the normalization scheme, the normalization morphism and the map from the
  generic object are `def`s, not fields;
* the universal property is an actual theorem, globally and not merely
  affinely;
* there is **no gluing boundary at all** — the gluing is already effective in
  Mathlib.

The only clause of the source not available as a theorem is the *finiteness*
of the normalization morphism ([Va3, proof of Prop. 3.4.1]), which is false
without further hypotheses (Nagata / excellence / finite type over an
arithmetic base) and is therefore isolated as one sharply indexed statement
`FiniteNormalizationTheorem`, a `Prop`-valued structure **indexed by the actual
morphism `ν`**.

## Main definitions

* `SchemeNormalizationData` — model, generic object, and the morphism between
  them; the normalization data are definitions.
* `SchemeNormalizationData.normalization`, `.nu`, `.toNormalization`,
  `.structureMorphism`.
* `IsNormalizationOfIn` — an actual (defined!) predicate saying that a given
  morphism `ν : N ⟶ Y` *is* the normalization of `Y` in `X`, namely that it is
  isomorphic over `Y` to the actual constructed `g.fromNormalization`.  This is
  the concrete predicate now used by the corrected preabelian source and
  `TargetMSpine`.
* `FiniteNormalizationTheorem` — the single remaining source clause.

## Main theorems

* `SchemeNormalizationData.toNormalization_nu`: the factorization
  `𝒢 → 𝓝 → M` of the generic morphism.
* `SchemeNormalizationData.nu_isIntegralHom`: `ν` is an actual integral
  morphism.
* `SchemeNormalizationData.desc`, `.desc_spec`, `.desc_unique`: the actual
  universal property, with uniqueness an actual equality of scheme morphisms.
* `SchemeNormalizationData.chartIso`: on every affine open of the model, the
  normalization has coordinate ring the *affine* normalization of
  `RequestProject/Concrete/AffineNormalization.lean`.
* `affineNormalizationIso`: in the affine case the scheme-theoretic
  normalization of `Spec A` in `Spec L` is actually `Spec (integralClosure A L)`.
* `isNormalizationOfIn_self`, `IsNormalizationOfIn.isIntegralHom`,
  `IsNormalizationOfIn.unique`, and the restrictiveness witness
  `not_isNormalizationOfIn_specRatToSpecInt`.
-/

namespace VasiuICM.SchemeNormalization

open AlgebraicGeometry CategoryTheory VasiuICM.AffineNormalization

universe u

/-! ## 1. The normalization datum -/

/-- **A normalization datum over an arithmetic base `S`** (in the source:
`S = Spec O_(v)`).

It carries the three objects the source keeps apart: the base model `model`
(Vasiu's `𝓜_{O_(v)}`), the specified generic object `generic` (Vasiu's
`Sh(G₁,X₁)/H_{1p}`, or the spectrum of its ring of fractions), and the actual
morphism between them.  The normalization itself is **not** a field: it is
constructed below from these data. -/
structure SchemeNormalizationData (S : Scheme.{u}) where
  /-- The base model `𝓜_{O_(v)}`. -/
  model : Scheme.{u}
  /-- Its structure morphism to the arithmetic base `Spec O_(v)`. -/
  modelToBase : model ⟶ S
  /-- The specified generic object, e.g. `Sh(G₁,X₁)/H_{1p}`. -/
  generic : Scheme.{u}
  /-- The actual morphism from the generic object to the model, "in" which the
  normalization is taken. -/
  genericToModel : generic ⟶ model
  [quasiCompact : QuasiCompact genericToModel]
  [quasiSeparated : QuasiSeparated genericToModel]

attribute [instance] SchemeNormalizationData.quasiCompact
attribute [instance] SchemeNormalizationData.quasiSeparated

namespace SchemeNormalizationData

variable {S : Scheme.{u}} (D : SchemeNormalizationData S)

/-- **The normalization of the model in the generic object** — an actual
scheme, defined (not postulated) as Mathlib's relative normalization
(Stacks 035H). -/
noncomputable def normalization : Scheme.{u} := D.genericToModel.normalization

/-- **The actual normalization morphism `ν : 𝓝 → 𝓜`** of
[Va3, proof of Prop. 3.4.1]. -/
noncomputable def nu : D.normalization ⟶ D.model := D.genericToModel.fromNormalization

/-- The actual dominant morphism from the generic object into the
normalization: the generic object still maps into the normalized model. -/
noncomputable def toNormalization : D.generic ⟶ D.normalization :=
  D.genericToModel.toNormalization

/-- The actual structure morphism of the normalized model over the arithmetic
base `Spec O_(v)`: this is the object that the source calls an integral
canonical model. -/
noncomputable def structureMorphism : D.normalization ⟶ S := D.nu ≫ D.modelToBase

/-- The generic morphism factors through the normalization: `𝒢 → 𝓝 → 𝓜`. -/
@[reassoc (attr := simp)]
theorem toNormalization_nu : D.toNormalization ≫ D.nu = D.genericToModel :=
  D.genericToModel.toNormalization_fromNormalization

/-- **The normalization morphism is integral** (the hypothesis-free half of
"the morphism `𝓝 → 𝓜_{O_(v)}` of `O_(v)`-schemes is finite"). -/
instance nu_isIntegralHom : IsIntegralHom D.nu :=
  inferInstanceAs (IsIntegralHom D.genericToModel.fromNormalization)

/-- The normalization morphism is in particular affine, hence separated. -/
instance nu_isAffineHom : IsAffineHom D.nu := inferInstance

/-- The map from the generic object into the normalization is dominant: the
normalization does not acquire components away from the generic object. -/
instance toNormalization_isDominant : IsDominant D.toNormalization :=
  inferInstanceAs (IsDominant D.genericToModel.toNormalization)

/-- If the generic object is reduced then so is the normalization
(Stacks 0AXN): Vasiu's models are normal, in particular reduced. -/
instance isReduced_normalization [IsReduced D.generic] : IsReduced D.normalization :=
  inferInstanceAs (IsReduced D.genericToModel.normalization)

/-- If the generic object is integral then so is the normalization. -/
instance isIntegral_normalization [IsIntegral D.generic] : IsIntegral D.normalization :=
  inferInstanceAs (IsIntegral D.genericToModel.normalization)

/-- Normalizing an already integral morphism changes nothing. -/
instance isIso_toNormalization [IsIntegralHom D.genericToModel] : IsIso D.toNormalization :=
  inferInstanceAs (IsIso D.genericToModel.toNormalization)

/-! ### The universal property -/

variable {T : Scheme.{u}} (f₁ : D.generic ⟶ T) (f₂ : T ⟶ D.model)

/-- **The universal property of the normalization**: any factorization of the
generic morphism through an integral `T ⟶ 𝓜` receives a canonical morphism from
the normalization. -/
noncomputable def desc [IsIntegralHom f₂] (H : D.genericToModel = f₁ ≫ f₂) :
    D.normalization ⟶ T :=
  D.genericToModel.normalizationDesc f₁ f₂ H

@[reassoc (attr := simp)]
theorem toNormalization_desc [IsIntegralHom f₂] (H : D.genericToModel = f₁ ≫ f₂) :
    D.toNormalization ≫ D.desc f₁ f₂ H = f₁ :=
  D.genericToModel.toNormalization_normalizationDesc f₁ f₂ H

@[reassoc (attr := simp)]
theorem desc_comp [IsIntegralHom f₂] (H : D.genericToModel = f₁ ≫ f₂) :
    D.desc f₁ f₂ H ≫ f₂ = D.nu :=
  D.genericToModel.normalizationDesc_comp f₁ f₂ H

/-- **Uniqueness in the universal property, as an actual equality of scheme
morphisms**: two morphisms out of the normalization into an affine
`𝓜`-scheme which agree after composing with `𝒢 → 𝓝` are equal. -/
theorem desc_unique {T : Scheme.{u}} (u v : D.normalization ⟶ T) (g : T ⟶ D.model)
    [IsAffineHom g] (hu : u ≫ g = D.nu) (hv : v ≫ g = D.nu)
    (h : D.toNormalization ≫ u = D.toNormalization ≫ v) : u = v :=
  Scheme.Hom.normalization.hom_ext (f := D.genericToModel) u v g h hu hv

/-! ### Affine charts: the scheme-level construction is the affine one -/

/-- **Affine charts.**  Over an affine open `U` of the model, the coordinate
ring of the normalization is exactly the *affine* normalization
`ringNormalizationIn Γ(𝓜,U) Γ(𝒢, ν⁻¹U)` of
`RequestProject/Concrete/AffineNormalization.lean`.  This is what makes the
global construction the same mathematics as the affine one. -/
noncomputable def chartIso {U : D.model.Opens} (hU : IsAffineOpen U) :
    letI := (D.genericToModel.app U).hom.toAlgebra
    Γ(D.normalization, D.nu ⁻¹ᵁ U) ≅
      CommRingCat.of (ringNormalizationIn Γ(D.model, U) Γ(D.generic, D.genericToModel ⁻¹ᵁ U)) :=
  D.genericToModel.normalizationObjIso hU

end SchemeNormalizationData

/-! ## 2. The affine case: the scheme normalization is `Spec` of the integral closure -/

section Affine

variable (A L : Type u) [CommRing A] [CommRing L] [Algebra A L]

/-- The actual morphism `Spec L ⟶ Spec A` induced by the specified generic
algebra. -/
noncomputable def specGenericMorphism : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A L))

/-- The affine normalization datum over `Spec A`: base model `Spec A`, generic
object `Spec L`. -/
noncomputable def affineData : SchemeNormalizationData (Spec (CommRingCat.of A)) where
  model := Spec (CommRingCat.of A)
  modelToBase := 𝟙 _
  generic := Spec (CommRingCat.of L)
  genericToModel := specGenericMorphism A L

instance isAffine_affineData_model : IsAffine (affineData A L).model :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))

/-- The normalization of an affine model in an affine generic object is
affine. -/
instance isAffine_affineNormalization : IsAffine (affineData A L).normalization :=
  isAffine_of_isAffineHom (affineData A L).nu

/-- The comparison of global sections: the ring of the scheme-theoretic
normalization of `Spec A` in `Spec L` is the affine normalization
`integralClosure A L`. -/
noncomputable def affineGlobalSectionsIso :
    Γ((affineData A L).normalization, ⊤) ≅ CommRingCat.of (ringNormalizationIn A L) := by
  letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of L), ⊤) :=
    ((affineData A L).genericToModel.app ⊤).hom.toAlgebra
  refine (affineData A L).chartIso (isAffineOpen_top _) ≪≫
    (congrRingEquiv (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
      (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv ?_).toCommRingCatIso
  ext x
  exact (congr($(Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (algebraMap A L))).hom x)).symm

/-- **The comparison respects the normalization morphism.**  Under the
identifications `Γ(Spec A, ⊤) ≅ A` and `Γ(𝓝, ⊤) ≅ integralClosure A L`, the
scheme-theoretic normalization morphism `ν` is the structural inclusion
`A → integralClosure A L`. -/
theorem affineGlobalSectionsIso_nu :
    (affineData A L).nu.appTop ≫ (affineGlobalSectionsIso A L).hom =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫
        CommRingCat.ofHom (algebraMap A (ringNormalizationIn A L)) := by
  rw [affineGlobalSectionsIso, Scheme.Hom.appTop,
    show (affineData A L).nu = (affineData A L).genericToModel.fromNormalization from rfl,
    Scheme.Hom.fromNormalization_app (affineData A L).genericToModel
      (isAffineOpen_top (Spec (CommRingCat.of A)))]
  simp only [SchemeNormalizationData.chartIso, Iso.trans_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  ext x
  exact congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap A L))).hom x)

/-- **The affine case, at the level of schemes.**  The scheme-theoretic
normalization of `Spec A` in `Spec L` is actually `Spec (integralClosure A L)`,
i.e. the `specNormalizationIn` of
`RequestProject/Concrete/AffineNormalization.lean`. -/
noncomputable def affineNormalizationIso :
    (affineData A L).normalization ≅ specNormalizationIn A L :=
  (affineData A L).normalization.isoSpec ≪≫
    Scheme.Spec.mapIso (affineGlobalSectionsIso A L).symm.op

/-- **The comparison is compatible with the normalization morphisms**: the
scheme-theoretic normalization morphism `ν` corresponds, under the isomorphism
`affineNormalizationIso`, to the affine normalization morphism
`Spec (integralClosure A L) ⟶ Spec A`. -/
theorem affineNormalizationIso_hom_normalizationMorphism :
    (affineNormalizationIso A L).hom ≫ normalizationMorphism A L = (affineData A L).nu := by
  have key : CommRingCat.ofHom (algebraMap A (ringNormalizationIn A L)) ≫
      (affineGlobalSectionsIso A L).inv
      = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (affineData A L).nu.appTop := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← affineGlobalSectionsIso_nu, Category.assoc]
    simp
  rw [affineNormalizationIso, normalizationMorphism, Iso.trans_hom, Category.assoc,
    Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom]
  show (affineData A L).normalization.isoSpec.hom ≫
      Spec.map (affineGlobalSectionsIso A L).inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (ringNormalizationIn A L))) = _
  rw [← Spec.map_comp, key, Spec.map_comp, Scheme.isoSpec, asIso_hom,
    ← Scheme.toSpecΓ_naturality_assoc (affineData A L).nu]
  rw [show (affineData A L).model.toSpecΓ
      = Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom from
    (SpecMap_ΓSpecIso_hom (CommRingCat.of A)).symm, ← Spec.map_comp]
  simp
  exact Category.comp_id _

end Affine

/-! ## 3. Base change, the remaining finiteness clause, and its nonvacuity -/

/-- **Base change of the normalization along a smooth morphism** (Stacks 03GV).
GST ST.tex uses exactly this when it asserts "`𝓝_{W(k)}` is the normalization
of the Zariski closure of `(Sh(G_ℚ,X)/H_p)_{B(k)}` in `𝓜_{W(k)}`": forming the
normalization commutes with the (smooth) base change `W(k) → O_(v)`. -/
theorem normalization_smoothBaseChange {X Y Y' : Scheme.{u}} (g : X ⟶ Y)
    [QuasiCompact g] [QuasiSeparated g] (h : Y' ⟶ Y) [Smooth h] :
    IsIso (g.normalizationPullback h) := inferInstance

/-- **The generic-library form of the finiteness clause.**

[Va3, proof of Prop. 3.4.1] (quoted in GST ST.tex) asserts that the
normalization morphism `𝓝 → 𝓜_{O_(v)}` is *finite*.  Integrality is proved
above with no hypotheses (`SchemeNormalizationData.nu_isIntegralHom`);
finiteness is **not** a formal consequence — it needs Nagata/excellence or
finiteness of the generic extension.  This structure states exactly that
missing clause, and nothing else, **indexed by the actual constructed morphism
`D.nu`**.

It is kept here because `SchemeNormalizationData` permits arbitrary bases, for
which the statement is false.  On the **Vasiu arithmetic pathway it is no longer
a boundary**: `RequestProject/Conditional/ArithmeticSchemeNormalizationFinite.lean`
*proves* it — from an affine cover of the model whose charts have module-finite
normalization (`finiteNormalizationTheorem_of_charts`), and unconditionally over
an arithmetic Dedekind base, over the localization `O_(v)` of the ring of
integers of a number field, over algebras integral over such a base, and over
normal Noetherian (e.g. smooth finite-type) arithmetic charts. -/
structure FiniteNormalizationTheorem {S : Scheme.{u}} (D : SchemeNormalizationData S) : Prop where
  /-- The actual normalization morphism `ν : 𝓝 → 𝓜` is an actual finite
  morphism of schemes. -/
  nu_isFinite : IsFinite D.nu

/-- The finiteness clause is **not vacuous and not automatic**: in the affine
case it holds precisely when the corresponding ring extension is finite. -/
theorem finiteNormalizationTheorem_affine (A L : Type u) [CommRing A] [CommRing L] [Algebra A L]
    (h : (CommRingCat.ofHom (algebraMap A (ringNormalizationIn A L))).hom.Finite) :
    FiniteNormalizationTheorem (affineData A L) := by
  haveI : IsFinite (normalizationMorphism A L) := normalizationMorphism_isFinite h
  refine ⟨?_⟩
  rw [← affineNormalizationIso_hom_normalizationMorphism]
  infer_instance

/-- **Nonvacuity of the finiteness clause.**  For a number field `K`, the
normalization of `Spec ℤ` in `Spec K` — the ring of integers — really is finite
over `Spec ℤ`.  This is the arithmetic situation of [Va3, 6.2.3], where
`E(Gᵢ,Xᵢ)_{(p)}` is the normalization of `ℤ_{(p)}` in the reflex field. -/
theorem finiteNormalizationTheorem_numberField (K : Type) [Field K] [NumberField K] :
    FiniteNormalizationTheorem (affineData ℤ K) :=
  finiteNormalizationTheorem_affine ℤ K
    (RingHom.finite_algebraMap.mpr (IsIntegralClosure.finite ℤ ℚ K (integralClosure ℤ K)))

/-! ## 4. The replacement for the external predicate `IsNormalizationOfIn` -/

/-- **`ν : N ⟶ Y` is the normalization of `Y` in `X`** (with respect to a
specified generic morphism `g : X ⟶ Y`).

This is an actual *definition*, not an external field: `ν` is a normalization
exactly when it is isomorphic, over `Y`, to the actual constructed morphism
`g.fromNormalization`.  It is indexed by the actual generic morphism, keeping
the source's distinction between the model `Y`, the generic object `X` and the
normalization `N`. -/
def IsNormalizationOfIn {X Y N : Scheme.{u}} (g : X ⟶ Y) [QuasiCompact g] [QuasiSeparated g]
    (nu : N ⟶ Y) : Prop :=
  ∃ e : N ≅ g.normalization, e.hom ≫ g.fromNormalization = nu

variable {X Y N : Scheme.{u}} (g : X ⟶ Y) [QuasiCompact g] [QuasiSeparated g]

/-- The constructed normalization morphism is a normalization. -/
theorem isNormalizationOfIn_self : IsNormalizationOfIn g g.fromNormalization :=
  ⟨Iso.refl _, by simp⟩

/-- A normalization morphism is an actual integral morphism of schemes.  In
particular the predicate is restrictive: no non-integral morphism can be a
normalization. -/
theorem IsNormalizationOfIn.isIntegralHom {nu : N ⟶ Y} (h : IsNormalizationOfIn g nu) :
    IsIntegralHom nu := by
  obtain ⟨e, rfl⟩ := h
  infer_instance

/-- Normalizations are unique up to an isomorphism over the model. -/
theorem IsNormalizationOfIn.unique {N₁ N₂ : Scheme.{u}} {nu₁ : N₁ ⟶ Y} {nu₂ : N₂ ⟶ Y}
    (h₁ : IsNormalizationOfIn g nu₁) (h₂ : IsNormalizationOfIn g nu₂) :
    ∃ e : N₁ ≅ N₂, e.hom ≫ nu₂ = nu₁ := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁ ≪≫ e₂.symm, by simp⟩

/-- The generic object always maps into a normalization compatibly. -/
theorem IsNormalizationOfIn.exists_lift {nu : N ⟶ Y} (h : IsNormalizationOfIn g nu) :
    ∃ t : X ⟶ N, t ≫ nu = g := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨g.toNormalization ≫ e.inv, by simp⟩

/-- Postcomposing the ambient model by an isomorphism does not change relative
normalization. -/
noncomputable def normalizationPostcomposeHom {Y' : Scheme.{u}}
    (e : Y ≅ Y') : (g ≫ e.hom).normalization ⟶ g.normalization :=
  (g ≫ e.hom).normalizationDesc g.toNormalization
    (g.fromNormalization ≫ e.hom) (by simp)

/-- The inverse comparison map for normalization after an isomorphic change
of ambient model. -/
noncomputable def normalizationPostcomposeInv {Y' : Scheme.{u}}
    (e : Y ≅ Y') : g.normalization ⟶ (g ≫ e.hom).normalization :=
  g.normalizationDesc (g ≫ e.hom).toNormalization
    ((g ≫ e.hom).fromNormalization ≫ e.inv) (by simp)

@[reassoc]
theorem normalizationPostcomposeHom_fromNormalization {Y' : Scheme.{u}}
    (e : Y ≅ Y') :
    normalizationPostcomposeHom g e ≫ g.fromNormalization =
      (g ≫ e.hom).fromNormalization ≫ e.inv := by
  apply (cancel_mono e.hom).mp
  simp [normalizationPostcomposeHom]

@[reassoc]
theorem normalizationPostcomposeInv_fromNormalization {Y' : Scheme.{u}}
    (e : Y ≅ Y') :
    normalizationPostcomposeInv g e ≫ (g ≫ e.hom).fromNormalization =
      g.fromNormalization ≫ e.hom := by
  apply (cancel_mono e.inv).mp
  simp [normalizationPostcomposeInv]

set_option maxHeartbeats 1000000 in
/-- Relative normalizations before and after an isomorphic change of the
ambient model are canonically isomorphic. -/
noncomputable def normalizationPostcomposeIso {Y' : Scheme.{u}}
    (e : Y ≅ Y') : (g ≫ e.hom).normalization ≅ g.normalization where
  hom := normalizationPostcomposeHom g e
  inv := normalizationPostcomposeInv g e
  hom_inv_id := by
    apply Scheme.Hom.normalization.hom_ext (f := g ≫ e.hom)
      (normalizationPostcomposeHom g e ≫ normalizationPostcomposeInv g e)
      (𝟙 _) (g ≫ e.hom).fromNormalization
    · simp [normalizationPostcomposeHom, normalizationPostcomposeInv]
    · rw [Category.assoc, normalizationPostcomposeInv_fromNormalization,
        ← Category.assoc, normalizationPostcomposeHom_fromNormalization]
      simp
    · simp
  inv_hom_id := by
    apply Scheme.Hom.normalization.hom_ext (f := g)
      (normalizationPostcomposeInv g e ≫ normalizationPostcomposeHom g e)
      (𝟙 _) g.fromNormalization
    · simp [normalizationPostcomposeHom, normalizationPostcomposeInv]
    · rw [Category.assoc, normalizationPostcomposeHom_fromNormalization,
        ← Category.assoc, normalizationPostcomposeInv_fromNormalization]
      simp
    · simp

/-- Normalization is invariant under replacing its ambient model by an
isomorphic one. -/
theorem IsNormalizationOfIn.postcompose_iso {Y' : Scheme.{u}} {nu : N ⟶ Y}
    (h : IsNormalizationOfIn g nu) (e : Y ≅ Y') :
    IsNormalizationOfIn (g ≫ e.hom) (nu ≫ e.hom) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a ≪≫ (normalizationPostcomposeIso g e).symm, ?_⟩
  have hinv : (normalizationPostcomposeIso g e).inv ≫
      (g ≫ e.hom).fromNormalization = g.fromNormalization ≫ e.hom :=
    normalizationPostcomposeInv_fromNormalization g e
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hinv]
  rw [← Category.assoc, ha]

/-- The comparison from the relative normalization after an isomorphic change
of generic source to the original relative normalization. -/
noncomputable def normalizationGenericPrecomposeHom {X' : Scheme.{u}}
    (e : X' ≅ X) : (e.hom ≫ g).normalization ⟶ g.normalization :=
  (e.hom ≫ g).normalizationDesc (e.hom ≫ g.toNormalization)
    g.fromNormalization (by simp)

/-- The inverse comparison after an isomorphic change of generic source. -/
noncomputable def normalizationGenericPrecomposeInv {X' : Scheme.{u}}
    (e : X' ≅ X) : g.normalization ⟶ (e.hom ≫ g).normalization :=
  g.normalizationDesc (e.inv ≫ (e.hom ≫ g).toNormalization)
    (e.hom ≫ g).fromNormalization (by simp)

@[reassoc]
theorem normalizationGenericPrecomposeHom_fromNormalization {X' : Scheme.{u}}
    (e : X' ≅ X) :
    normalizationGenericPrecomposeHom g e ≫ g.fromNormalization =
      (e.hom ≫ g).fromNormalization := by
  simp [normalizationGenericPrecomposeHom]

@[reassoc]
theorem normalizationGenericPrecomposeInv_fromNormalization {X' : Scheme.{u}}
    (e : X' ≅ X) :
    normalizationGenericPrecomposeInv g e ≫
        (e.hom ≫ g).fromNormalization = g.fromNormalization := by
  simp [normalizationGenericPrecomposeInv]

set_option maxHeartbeats 1000000 in
/-- Relative normalization is invariant under replacing the specified generic
object by an isomorphic one. -/
noncomputable def normalizationGenericPrecomposeIso {X' : Scheme.{u}}
    (e : X' ≅ X) : (e.hom ≫ g).normalization ≅ g.normalization where
  hom := normalizationGenericPrecomposeHom g e
  inv := normalizationGenericPrecomposeInv g e
  hom_inv_id := by
    apply Scheme.Hom.normalization.hom_ext (f := e.hom ≫ g)
      (normalizationGenericPrecomposeHom g e ≫
        normalizationGenericPrecomposeInv g e)
      (𝟙 _) (e.hom ≫ g).fromNormalization
    · simp [normalizationGenericPrecomposeHom,
        normalizationGenericPrecomposeInv]
    · rw [Category.assoc,
        normalizationGenericPrecomposeInv_fromNormalization,
        normalizationGenericPrecomposeHom_fromNormalization]
    · simp
  inv_hom_id := by
    apply Scheme.Hom.normalization.hom_ext (f := g)
      (normalizationGenericPrecomposeInv g e ≫
        normalizationGenericPrecomposeHom g e)
      (𝟙 _) g.fromNormalization
    · simp [normalizationGenericPrecomposeHom,
        normalizationGenericPrecomposeInv]
    · rw [Category.assoc,
        normalizationGenericPrecomposeHom_fromNormalization,
        normalizationGenericPrecomposeInv_fromNormalization]
    · simp

/-- Replacing the specified generic object by an isomorphic source preserves
the normalization property. -/
theorem IsNormalizationOfIn.generic_precompose_iso {X' : Scheme.{u}}
    {nu : N ⟶ Y} (h : IsNormalizationOfIn g nu) (e : X' ≅ X) :
    IsNormalizationOfIn (e.hom ≫ g) nu := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a ≪≫ (normalizationGenericPrecomposeIso g e).symm, ?_⟩
  change a.hom ≫ normalizationGenericPrecomposeInv g e ≫
      (e.hom ≫ g).fromNormalization = nu
  rw [normalizationGenericPrecomposeInv_fromNormalization, ha]

/-- Precomposing a normalization morphism by an isomorphism of its source
gives another normalization of the same model. -/
theorem IsNormalizationOfIn.precompose_iso {N' : Scheme.{u}} {nu : N ⟶ Y}
    (h : IsNormalizationOfIn g nu) (e : N' ≅ N) :
    IsNormalizationOfIn g (e.hom ≫ nu) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨e ≪≫ a, by simp [ha]⟩

set_option maxHeartbeats 1000000 in
/-- If `T` is already normal in the generic object `X`, then the universal
comparison from the normalization of an ambient scheme `Y` in `X` to any
integral intermediate model `T` is an isomorphism. -/
theorem normalizationDesc_isIso_of_isNormalization_id
    {T : Scheme.{u}} (j : X ⟶ T) [QuasiCompact j] [QuasiSeparated j]
    (q : T ⟶ Y) [IsIntegralHom q]
    (h : IsNormalizationOfIn j (𝟙 T)) :
    IsIso ((j ≫ q).normalizationDesc j q rfl) := by
  obtain ⟨e, he⟩ := h
  have hfrom : j.fromNormalization = e.inv := by
    apply (cancel_epi e.hom).mp
    rw [he]
    simp
  letI : IsIso j.fromNormalization := hfrom ▸ inferInstance
  let f := j ≫ q
  let d := f.normalizationDesc j q rfl
  haveI : IsIntegralHom d := by
    dsimp only [d]
    infer_instance
  let b := j.normalizationDesc f.toNormalization d
    (f.toNormalization_normalizationDesc j q rfl).symm
  have hb_to : j.toNormalization ≫ b = f.toNormalization := by
    exact j.toNormalization_normalizationDesc f.toNormalization d _
  have hb_from : b ≫ d = j.fromNormalization := by
    exact j.normalizationDesc_comp f.toNormalization d _
  let s := inv j.fromNormalization ≫ b
  have hsd : s ≫ d = 𝟙 T := by
    simp only [s, Category.assoc, hb_from]
    simp
  have hds : d ≫ s = 𝟙 f.normalization := by
    apply Scheme.Hom.normalization.hom_ext (f := f)
      (d ≫ s) (𝟙 _) f.fromNormalization
    · have hfd : f.toNormalization ≫ d = j :=
        f.toNormalization_normalizationDesc j q rfl
      calc
        f.toNormalization ≫ (d ≫ s) = j ≫ s := by
          rw [← Category.assoc, hfd]
        _ = j.toNormalization ≫ b := by
          have hjinv : j ≫ inv j.fromNormalization = j.toNormalization := by
            apply (cancel_mono j.fromNormalization).mp
            simp [Category.assoc]
          simpa only [s, Category.assoc] using
            congrArg (fun z => z ≫ b) hjinv
        _ = f.toNormalization := hb_to
        _ = f.toNormalization ≫ 𝟙 f.normalization := by simp
    · calc
        (d ≫ s) ≫ f.fromNormalization =
            (d ≫ s) ≫ (d ≫ q) := by
              rw [f.normalizationDesc_comp j q rfl]
        _ = d ≫ (s ≫ d) ≫ q := by simp only [Category.assoc]
        _ = d ≫ q := by rw [hsd]; simp
        _ = f.fromNormalization := f.normalizationDesc_comp j q rfl
    · simp
  exact ⟨⟨s, hds, hsd⟩⟩

/-- Equality transport for the preceding theorem.  This is the form used when
the ambient generic morphism is definitionally packaged and its factorization
through the normal intermediate model is a proved equality. -/
theorem normalizationDesc_isIso_of_factorization
    (g' : X ⟶ Y) [QuasiCompact g'] [QuasiSeparated g']
    {T : Scheme.{u}} (j : X ⟶ T) [QuasiCompact j] [QuasiSeparated j]
    (q : T ⟶ Y) [IsIntegralHom q]
    (H : g' = j ≫ q) (h : IsNormalizationOfIn j (𝟙 T)) :
    IsIso (g'.normalizationDesc j q H) := by
  subst g'
  exact normalizationDesc_isIso_of_isNormalization_id j q h

/-- Normalization is transitive across an integral intermediate model: if
`T` is the normalization of itself in `X` and `T ⟶ Y` is integral, then
`T ⟶ Y` is the normalization of `Y` in `X`. -/
theorem IsNormalizationOfIn.comp_integral_id
    {T : Scheme.{u}} (j : X ⟶ T) [QuasiCompact j] [QuasiSeparated j]
    (q : T ⟶ Y) [IsIntegralHom q]
    (h : IsNormalizationOfIn j (𝟙 T)) :
    IsNormalizationOfIn (j ≫ q) q := by
  let d := (j ≫ q).normalizationDesc j q rfl
  letI : IsIso d := normalizationDesc_isIso_of_isNormalization_id j q h
  refine ⟨(asIso d).symm, ?_⟩
  change inv d ≫ (j ≫ q).fromNormalization = q
  calc
    inv d ≫ (j ≫ q).fromNormalization = inv d ≫ (d ≫ q) := by
      rw [(j ≫ q).normalizationDesc_comp j q rfl]
    _ = q := by simp

/-! ### The affine normalization really is a normalization -/

/-- The affine construction of
`RequestProject/Concrete/AffineNormalization.lean` satisfies the predicate:
`Spec (integralClosure A L) ⟶ Spec A` *is* the normalization of `Spec A` in
`Spec L`. -/
theorem isNormalizationOfIn_normalizationMorphism (A L : Type u) [CommRing A] [CommRing L]
    [Algebra A L] :
    IsNormalizationOfIn (specGenericMorphism A L) (normalizationMorphism A L) :=
  ⟨(affineNormalizationIso A L).symm, by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact (affineNormalizationIso_hom_normalizationMorphism A L).symm⟩

/-- For an integrally closed domain, the affine normalization morphism in its
own fraction field is an isomorphism.  This is the scheme form of
`integralClosure A (Frac A) = A`. -/
theorem normalizationMorphism_isIso_of_isIntegrallyClosed
    (A K : Type u) [CommRing A] [IsDomain A] [CommRing K] [Algebra A K]
    [IsFractionRing A K] [IsIntegrallyClosed A] :
    IsIso (normalizationMorphism A K) := by
  let e : ringNormalizationIn A K ≃ₐ[A] A :=
    (Subalgebra.equivOfEq _ _ (ringNormalizationIn_self_of_isIntegrallyClosed A K)).trans
      (Algebra.botEquivOfInjective (IsFractionRing.injective A K))
  have hbij : Function.Bijective (algebraMap A (ringNormalizationIn A K)) := by
    constructor
    · intro x y hxy
      have := congrArg e hxy
      simpa using this
    · intro y
      refine ⟨e y, ?_⟩
      apply e.injective
      simp
  haveI : IsIso (CommRingCat.ofHom (algebraMap A (ringNormalizationIn A K))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  change IsIso (Spec.map (CommRingCat.ofHom (algebraMap A (ringNormalizationIn A K))))
  infer_instance

/-- The identity model `Spec A` is the normalization of itself in its generic
point whenever `A` is integrally closed.  This is the concrete normalization
fact needed by the DVR nonvacuity model of the preabelian transfer. -/
theorem isNormalizationOfIn_id_of_isIntegrallyClosed
    (A K : Type u) [CommRing A] [IsDomain A] [CommRing K] [Algebra A K]
    [IsFractionRing A K] [IsIntegrallyClosed A] :
    IsNormalizationOfIn (specGenericMorphism A K) (𝟙 (Spec (CommRingCat.of A))) := by
  letI := normalizationMorphism_isIso_of_isIntegrallyClosed A K
  obtain ⟨e, he⟩ := isNormalizationOfIn_normalizationMorphism A K
  refine ⟨(asIso (normalizationMorphism A K)).symm ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he]
  simp

/-! ### The predicate is restrictive -/

/-- `ℚ` is not integral over `ℤ`. -/
theorem not_isIntegral_algebraMap_int_rat : ¬ (algebraMap ℤ ℚ).IsIntegral := by
  intro h
  have hmem : (1 / 2 : ℚ) ∈ ringNormalizationIn ℤ ℚ := h (1 / 2 : ℚ)
  rw [ringNormalizationIn_int_rat, Algebra.mem_bot] at hmem
  obtain ⟨n, hn⟩ := hmem
  have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
    rw [show ((n : ℚ)) = ((algebraMap ℤ ℚ) n) from rfl, hn]
    norm_num
  have : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- **The predicate is restrictive**: the actual morphism `Spec ℚ ⟶ Spec ℤ` is
not the normalization of `Spec ℤ` in anything, because it is not integral.  In
particular `IsNormalizationOfIn` is not `True` in disguise. -/
theorem not_isNormalizationOfIn_specRatToSpecInt {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of ℤ)) [QuasiCompact g] [QuasiSeparated g] :
    ¬ IsNormalizationOfIn g (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) := by
  intro hg
  have hint := hg.isIntegralHom
  rw [IsIntegralHom.SpecMap_iff] at hint
  exact not_isIntegral_algebraMap_int_rat hint

end VasiuICM.SchemeNormalization
