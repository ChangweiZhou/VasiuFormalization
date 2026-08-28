import RequestProject.Conditional.ICMBaseChangeCore
import RequestProject.Conditional.SchemeNormalization

/-!
# Compatibility of the normalization with the arithmetic base change

## The source clauses formalized here

References are to `Va3_src/Va3_2003.tex` (Vasiu, *Integral canonical models of Shimura
varieties of preabelian type*) and to `GST_src/ST.tex`.

* **[Va3, proof of Prop. 3.4.1]** — the integral canonical model is obtained as the
  *normalization* `𝓝 → 𝓜_{O_(v)}` of an integral model in a generic object, with `ν` finite.
* **[Va3, 3.2.3.3]**, **[Va3, 3.2.13]** — the arithmetic base changes `i_O : O ↪ O₁` along
  which models are transported and descended; here `Spec O' ⟶ Spec O`.
* **[GST, 8.2]** — "`𝓝_{W(k)}` is the normalization of the Zariski closure of
  `(Sh(G_ℚ,X)/H_p)_{B(k)}` in `𝓜_{W(k)}`": forming the normalization commutes with the base
  change used there.

The normalization infrastructure itself is **consumed, not duplicated**, from
`SchemeNormalization.lean` (Scheme 1): the normalization datum, the constructed normalization
`𝓝`, the morphism `ν`, and Mathlib's actual smooth-base-change comparison morphism
`Scheme.Hom.normalizationPullback` together with its actual isomorphy for smooth base changes
(Stacks 03GV).  The base-change infrastructure is consumed from `ICMBaseChangeCore.lean`.

## Main results

* `baseChangeNormalizationData` — the actual normalization datum over `O'` obtained by base
  changing an actual normalization datum over `O`: the model is `𝓜_{O'}`, and the generic
  object is the actual pullback `𝒢 ×_𝓜 𝓜_{O'}`.
* `normalizationBaseChangeComparison` — the actual canonical morphism
  `(normalization over O') ⟶ (normalization over O)_{O'}`, over `Spec O'` and compatible with
  the two morphisms `ν`.
* `isIso_normalizationBaseChangeComparison`, `normalizationBaseChangeIsoOverBase` — it is an
  actual isomorphism as soon as `Spec O' ⟶ Spec O` is smooth (in particular étale), which is
  exactly the situation of [Va3, 3.2.13] and [GST, 8.2].
-/

namespace VasiuICM.ICMBaseChange

open AlgebraicGeometry CategoryTheory Limits
open VasiuICM.ICMGeometry VasiuICM.SchemeNormalization

universe u

variable {O O' : Type u} [CommRing O] [CommRing O'] (B : ArithmeticBaseMap O O')
  (D : SchemeNormalizationData (baseScheme O))

/-! ## 1. The base changed normalization datum -/

/-- **The base change of an actual normalization datum** along an actual morphism of
arithmetic bases ([Va3, 3.2.3.3], [Va3, 3.2.13]).

The model is the actual base change `𝓜_{O'}` of [Va3, 3.2.3.3], and the generic object is the
actual fibre product `𝒢 ×_𝓜 𝓜_{O'}` — the base change of the generic object of the datum,
taken over the model.  No new normalization is introduced: the normalization of this datum is
the one constructed in Scheme 1. -/
noncomputable def baseChangeNormalizationData : SchemeNormalizationData (baseScheme O') where
  model := baseChangeModel B D.modelToBase
  modelToBase := baseChangeStruct B D.modelToBase
  generic := pullback D.genericToModel (baseChangeProj B D.modelToBase)
  genericToModel := pullback.snd D.genericToModel (baseChangeProj B D.modelToBase)

@[simp]
theorem baseChangeNormalizationData_model :
    (baseChangeNormalizationData B D).model = baseChangeModel B D.modelToBase := rfl

@[simp]
theorem baseChangeNormalizationData_modelToBase :
    (baseChangeNormalizationData B D).modelToBase = baseChangeStruct B D.modelToBase := rfl

@[simp]
theorem baseChangeNormalizationData_genericToModel :
    (baseChangeNormalizationData B D).genericToModel =
      pullback.snd D.genericToModel (baseChangeProj B D.modelToBase) := rfl

/-! ## 2. The comparison of the two normalizations -/

/-- The actual base change `𝓝_{O'} = 𝓝 ×_𝓜 𝓜_{O'}` of the normalization, presented as an
actual fibre product over the model.  Both descriptions of the base change of `𝓝` — as
`𝓝 ×_{Spec O} Spec O'` and as `𝓝 ×_𝓜 𝓜_{O'}` — are actual fibre products of the same cospan,
so they are canonically isomorphic. -/
noncomputable def normalizationBaseChangeIso :
    baseChangeModel B D.structureMorphism ≅
      pullback D.nu (baseChangeProj B D.modelToBase) :=
  (isPullback_baseChangeMap B D.nu (rfl : D.nu ≫ D.modelToBase = D.structureMorphism)).isoIsPullback
    _ _ (IsPullback.of_hasPullback D.nu (baseChangeProj B D.modelToBase))

@[reassoc (attr := simp)]
theorem normalizationBaseChangeIso_hom_snd :
    (normalizationBaseChangeIso B D).hom ≫ pullback.snd D.nu (baseChangeProj B D.modelToBase) =
      baseChangeMap B D.nu (rfl : D.nu ≫ D.modelToBase = D.structureMorphism) :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

@[reassoc (attr := simp)]
theorem normalizationBaseChangeIso_inv_baseChangeMap :
    (normalizationBaseChangeIso B D).inv ≫
        baseChangeMap B D.nu (rfl : D.nu ≫ D.modelToBase = D.structureMorphism) =
      pullback.snd D.nu (baseChangeProj B D.modelToBase) := by
  rw [← normalizationBaseChangeIso_hom_snd B D, Iso.inv_hom_id_assoc]

/-- **§10: the canonical comparison of the normalization taken over `O'` with the base change
of the normalization taken over `O`.**

The morphism `𝓝(𝓜_{O'}) ⟶ 𝓝(𝓜)_{O'}` is Mathlib's actual comparison morphism between the
normalization of a pullback and the pullback of the normalization, transported along the
canonical identification of the two descriptions of `𝓝_{O'}`.  It is *not* a new datum. -/
noncomputable def normalizationBaseChangeComparison :
    (baseChangeNormalizationData B D).normalization ⟶ baseChangeModel B D.structureMorphism :=
  D.genericToModel.normalizationPullback (baseChangeProj B D.modelToBase) ≫
    (normalizationBaseChangeIso B D).inv

/-- **The comparison is compatible with the two normalization morphisms `ν`**: the base change
of `ν : 𝓝 ⟶ 𝓜` is the `ν` of the base changed datum ([Va3, proof of Prop. 3.4.1] transported
along [Va3, 3.2.3.3]). -/
@[reassoc]
theorem normalizationBaseChangeComparison_nu :
    normalizationBaseChangeComparison B D ≫
        baseChangeMap B D.nu (rfl : D.nu ≫ D.modelToBase = D.structureMorphism) =
      (baseChangeNormalizationData B D).nu := by
  rw [normalizationBaseChangeComparison, Category.assoc,
    normalizationBaseChangeIso_inv_baseChangeMap]
  exact Scheme.Hom.normalizationPullback_snd _ _

/-- **The comparison is a morphism over `Spec O'`**: the normalization over `O'` and the base
change of the normalization over `O` are compared as actual `O'`-schemes. -/
@[reassoc]
theorem normalizationBaseChangeComparison_structureMorphism :
    normalizationBaseChangeComparison B D ≫ baseChangeStruct B D.structureMorphism =
      (baseChangeNormalizationData B D).structureMorphism := by
  have h : baseChangeMap B D.nu (rfl : D.nu ≫ D.modelToBase = D.structureMorphism) ≫
      baseChangeStruct B D.modelToBase = baseChangeStruct B D.structureMorphism :=
    baseChangeMap_struct _ _ _
  rw [← h, ← Category.assoc, normalizationBaseChangeComparison_nu]
  rfl

/-! ## 3. Smooth (in particular étale) arithmetic base changes -/

/-- **§10: normalization commutes with a smooth arithmetic base change** (Stacks 03GV, used in
this form in [GST, 8.2] and in [Va3, 3.2.13]).

If `Spec O' ⟶ Spec O` is smooth then the canonical comparison morphism is an actual
isomorphism: the normalization of the base changed model *is* the base change of the
normalization.  The proof is Mathlib's actual smooth base change theorem for the
normalization, applied to the actual projection `𝓜_{O'} ⟶ 𝓜`, which is smooth by Mathlib's
actual base-change stability. -/
theorem isIso_normalizationBaseChangeComparison (hB : Smooth B.baseMap) :
    IsIso (normalizationBaseChangeComparison B D) := by
  haveI := hB
  haveI : Smooth (baseChangeProj B D.modelToBase) :=
    inferInstanceAs (Smooth (pullback.fst D.modelToBase B.baseMap))
  haveI : IsIso (D.genericToModel.normalizationPullback (baseChangeProj B D.modelToBase)) :=
    normalization_smoothBaseChange D.genericToModel (baseChangeProj B D.modelToBase)
  exact inferInstanceAs (IsIso (_ ≫ (normalizationBaseChangeIso B D).inv))

/-- **§10: normalization commutes with an étale arithmetic base change** — the case actually
used in [Va3, 3.2.13] (descent of integral models along an étale extension `O_(v) → O_(v')`
of discrete valuation rings). -/
theorem isIso_normalizationBaseChangeComparison_of_etale (hB : Etale B.baseMap) :
    IsIso (normalizationBaseChangeComparison B D) := by
  haveI := hB
  exact isIso_normalizationBaseChangeComparison B D inferInstance

/-- **The actual isomorphism `𝓝(𝓜_{O'}) ≅ 𝓝(𝓜)_{O'}` over `Spec O'`** for a smooth arithmetic
base change: the normalization over `O` and the normalization over `O'` are actually
identified, compatibly with the morphisms `ν` and with the structure morphisms to
`Spec O'`. -/
noncomputable def normalizationBaseChangeIsoOverBase (hB : Smooth B.baseMap) :
    (baseChangeNormalizationData B D).normalization ≅ baseChangeModel B D.structureMorphism :=
  haveI := isIso_normalizationBaseChangeComparison B D hB
  asIso (normalizationBaseChangeComparison B D)

@[simp]
theorem normalizationBaseChangeIsoOverBase_hom (hB : Smooth B.baseMap) :
    (normalizationBaseChangeIsoOverBase B D hB).hom = normalizationBaseChangeComparison B D :=
  rfl

/-- The identification of the two normalizations is an actual isomorphism of `O'`-schemes. -/
theorem normalizationBaseChangeIsoOverBase_over (hB : Smooth B.baseMap) :
    (normalizationBaseChangeIsoOverBase B D hB).hom ≫ baseChangeStruct B D.structureMorphism =
      (baseChangeNormalizationData B D).structureMorphism :=
  normalizationBaseChangeComparison_structureMorphism B D

end VasiuICM.ICMBaseChange
