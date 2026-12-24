import RequestProject.Conditional.ICMExtensionPropertyBaseChange
import RequestProject.Conditional.HeckeEquivariantICM

/-!
# Hecke-equivariant base change of integral canonical models

## The source clauses formalized here

All references are to `Va3_src/Va3_2003.tex` (Vasiu, *Integral canonical models of Shimura
varieties of preabelian type*).

* **[Va3, 3.2.3 1)]** — "An integral model of `Sh_H(G,X)` over `O` is a faithfully flat scheme
  `𝓜` over `O` together with a `G(𝔸_f^p)`-continuous action and a `G(𝔸_f^p)`-equivariant
  isomorphism `𝓜_L ⥲ Sh_H(G,X)_L`."  Base changing an integral model along `i_O : O ↪ O₁`
  must transport the action and the equivariance clause; this file proves that it does.
* **[Va3, 3.2.3 2)]** — "for any inclusion `H₂ ⊂ H₁` of compact open subgroups of `H₀`, the
  natural morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale morphism between smooth schemes of finite
  type over `O`."  The projections `𝓜 ⟶ 𝓜/H` and the transition morphisms base change, and
  the base-changed projections are still level invariant; moreover there is a canonical
  comparison `𝓜_{O'}/H ⟶ (𝓜/H)_{O'}`.
* **[Va3, 3.2.3.3 2)]**, **[Va3, 3.2.13]** — the base change / descent situation itself, which
  is consumed from `ICMExtensionPropertyBaseChange.lean`.

No new Shimura semantics is introduced here: the prime-to-`p` layer is consumed from
`FiniteLevelIntegralModels.lean` and `HeckeEquivariantICM.lean`, the base-change layer from
`ICMBaseChangeCore.lean` and `ICMExtensionPropertyBaseChange.lean`.

## Main results

* `heckeBaseChangeOver` — the actual base-changed action on `𝓜_{O'}`, with the actual
  formulas for the underlying morphisms on both projections.
* `baseChangeMap_invariant` together with the core's `baseChangeMap_triangle` — **level
  subgroups and quotient transitions base change compatibly** ([Va3, 3.2.3 2)]).
* `existsUnique_quotientBaseChangeComparison`, `quotientBaseChangeComparison_structMor` — the
  actual canonical comparison `𝓜_{O'}/H ⟶ (𝓜/H)_{O'}` over `Spec O'`, and
  `isIso_quotientBaseChangeComparison` giving exactly when it is an isomorphism.
* `genericFibreBaseChangeIso_equivariant` — the canonical comparison of generic fibres of
  §1 of the round is **equivariant**.
* `inducedGenericAction_baseChange` — the induced action on the generic variety base changes:
  the generic action of the base-changed model *is* the base change of the generic action.
* `equivariant_baseChange_isICM` — **the Hecke-equivariant integral canonical model base
  change theorem**, under exactly the hypotheses of `baseChange_isICM`.
-/

namespace VasiuICM.ICMBaseChange

open AlgebraicGeometry CategoryTheory Limits
open VasiuICM.ICMGeometry VasiuICM.FiniteLevel VasiuICM.HeckeICM

universe u v

/-! ## 1. The underlying morphisms of a base-changed automorphism -/

section AutBaseChange

variable {S S' M : Scheme.{u}}

/-- The underlying morphism of the base change of an automorphism over the base commutes with
the projection to the original scheme.  This is the actual content of the transport of the
`G(𝔸_f^p)`-action of [Va3, 3.2.3 1)] along a morphism of arithmetic bases. -/
@[reassoc (attr := simp)]
theorem baseChangeAut_toHom_fst (g : S' ⟶ S) (f : M ⟶ S) (γ : AutOver f) :
    (baseChangeAut g f γ).toHom ≫ pullback.fst f g = pullback.fst f g ≫ γ.toHom := by
  show ((Over.pullback g).map γ.asIso.hom).left ≫ pullback.fst f g = _
  simp [Over.pullback, AutOver.toHom]

/-- The base change of an automorphism over the base is again an automorphism over the new
base. -/
@[reassoc (attr := simp)]
theorem baseChangeAut_toHom_snd (g : S' ⟶ S) (f : M ⟶ S) (γ : AutOver f) :
    (baseChangeAut g f γ).toHom ≫ pullback.snd f g = pullback.snd f g :=
  AutOver.toHom_over _

end AutBaseChange

variable {O O' : Type u} [CommRing O] [CommRing O'] (B : ArithmeticBaseMap O O')
  {M N X : Scheme.{u}} {Γ : Type v} [Group Γ]

/-! ## 2. Base change of the prime-to-`p` action ([Va3, 3.2.3 1)]) -/

/-- **The base-changed action** of the prime-to-`p` group on `𝓜_{O'}`: the actual action of
[Va3, 3.2.3 1)] transported along the actual morphism of arithmetic bases `Spec O' ⟶ Spec O`
of [Va3, 3.2.3.3].  It is not a new datum — it is the base change functor applied to the
given action. -/
noncomputable def heckeBaseChangeOver {f : M ⟶ baseScheme O} (ρ : HeckeAction Γ f) :
    HeckeAction Γ (baseChangeStruct B f) :=
  heckeBaseChange B.baseMap ρ

@[reassoc (attr := simp)]
theorem heckeBaseChangeOver_toHom_proj {f : M ⟶ baseScheme O} (ρ : HeckeAction Γ f) (γ : Γ) :
    (heckeBaseChangeOver B ρ γ).toHom ≫ baseChangeProj B f =
      baseChangeProj B f ≫ (ρ γ).toHom :=
  baseChangeAut_toHom_fst B.baseMap f (ρ γ)

@[reassoc (attr := simp)]
theorem heckeBaseChangeOver_toHom_struct {f : M ⟶ baseScheme O} (ρ : HeckeAction Γ f) (γ : Γ) :
    (heckeBaseChangeOver B ρ γ).toHom ≫ baseChangeStruct B f = baseChangeStruct B f :=
  baseChangeAut_toHom_snd B.baseMap f (ρ γ)

/-! ## 3. Base change of level projections and quotient transitions

The base change of a morphism of `O`-schemes, its functoriality, and the fact that triangles
of `O`-morphisms base change (`baseChangeMap_triangle`, which for the transitions of the
finite-level tower of [Va3, 3.2.3 2)] is exactly the compatibility asked for here) are
consumed from the geometric core. -/

/-- **Level invariance base changes**: if a morphism out of the model is invariant under a
level `H`, so is its base change under the base-changed action ([Va3, 3.2.3 2)]). -/
theorem baseChangeMap_invariant {f : M ⟶ baseScheme O} (ρ : HeckeAction Γ f) (H : Subgroup Γ)
    {fN : N ⟶ baseScheme O} (π : M ⟶ N) (hπ : π ≫ fN = f)
    (hinv : ∀ γ ∈ H, (ρ γ).toHom ≫ π = π) :
    ∀ γ ∈ H, (heckeBaseChangeOver B ρ γ).toHom ≫ baseChangeMap B π hπ =
      baseChangeMap B π hπ := by
  intro γ hγ
  refine baseChange_hom_ext B ?_ ?_
  · rw [Category.assoc, baseChangeMap_proj, heckeBaseChangeOver_toHom_proj_assoc, hinv γ hγ]
  · rw [Category.assoc, baseChangeMap_struct, heckeBaseChangeOver_toHom_struct]

/-! ## 4. The canonical comparison `𝓜_{O'}/H ⟶ (𝓜/H)_{O'}` -/

section QuotientComparison

variable {f : M ⟶ baseScheme O} {ρ : HeckeAction Γ f} {H : Subgroup Γ} {Q Q' : Scheme.{u}}
  {π : M ⟶ Q} {π' : baseChangeModel B f ⟶ Q'}

/-- **The base change of a finite-level projection is invariant under the base-changed
level** ([Va3, 3.2.3 2)]). -/
theorem isFiniteLevelQuotient_baseChangeMap_invariant (hq : IsFiniteLevelQuotient ρ H π) :
    ∀ γ ∈ H, (heckeBaseChangeOver B ρ γ).toHom ≫ baseChangeMap B π hq.proj_structMor =
      baseChangeMap B π hq.proj_structMor :=
  baseChangeMap_invariant B ρ H π hq.proj_structMor hq.invariant

/-- **The canonical comparison morphism `𝓜_{O'}/H ⟶ (𝓜/H)_{O'}`.**

Given an actual quotient `𝓜/H` over `O` and an actual quotient of the base-changed model by
the base-changed action, the base change of the projection `𝓜 ⟶ 𝓜/H` is invariant, hence
factors *uniquely* through `𝓜_{O'}/H`.  This is the actual comparison of the two finite-level
towers of [Va3, 3.2.3 2)] over `O` and over `O'`; no assumption that quotients commute with
base change is made. -/
theorem existsUnique_quotientBaseChangeComparison (hq : IsFiniteLevelQuotient ρ H π)
    (hq' : IsFiniteLevelQuotient (heckeBaseChangeOver B ρ) H π') :
    ∃! c : Q' ⟶ baseChangeModel B hq.structMor,
      π' ≫ c = baseChangeMap B π hq.proj_structMor :=
  hq'.universal _ (isFiniteLevelQuotient_baseChangeMap_invariant B hq)

/-- The comparison morphism of `existsUnique_quotientBaseChangeComparison`. -/
noncomputable def quotientBaseChangeComparison (hq : IsFiniteLevelQuotient ρ H π)
    (hq' : IsFiniteLevelQuotient (heckeBaseChangeOver B ρ) H π') :
    Q' ⟶ baseChangeModel B hq.structMor :=
  hq'.desc _ (isFiniteLevelQuotient_baseChangeMap_invariant B hq)

@[reassoc (attr := simp)]
theorem proj_quotientBaseChangeComparison (hq : IsFiniteLevelQuotient ρ H π)
    (hq' : IsFiniteLevelQuotient (heckeBaseChangeOver B ρ) H π') :
    π' ≫ quotientBaseChangeComparison B hq hq' = baseChangeMap B π hq.proj_structMor :=
  hq'.proj_desc _ _

/-- **The comparison `𝓜_{O'}/H ⟶ (𝓜/H)_{O'}` is a morphism over `Spec O'`** — the finite-level
quotients of [Va3, 3.2.3 2)] are compared as `O'`-schemes. -/
@[reassoc]
theorem quotientBaseChangeComparison_structMor (hq : IsFiniteLevelQuotient ρ H π)
    (hq' : IsFiniteLevelQuotient (heckeBaseChangeOver B ρ) H π') :
    quotientBaseChangeComparison B hq hq' ≫ baseChangeStruct B hq.structMor = hq'.structMor := by
  refine hq'.hom_ext ?_
  rw [proj_quotientBaseChangeComparison_assoc, baseChangeMap_struct, hq'.proj_structMor]

/-- **The comparison is an isomorphism exactly when the base-changed projection is itself a
quotient by the level**, i.e. exactly when forming `𝓜/H` commutes with the base change of
[Va3, 3.2.3.3]. -/
theorem isIso_quotientBaseChangeComparison (hq : IsFiniteLevelQuotient ρ H π)
    (hq' : IsFiniteLevelQuotient (heckeBaseChangeOver B ρ) H π')
    (hbc : IsFiniteLevelQuotient (heckeBaseChangeOver B ρ) H
      (baseChangeMap B π hq.proj_structMor)) :
    IsIso (quotientBaseChangeComparison B hq hq') := by
  refine ⟨hbc.desc π' hq'.invariant, ?_, ?_⟩
  · refine hq'.hom_ext ?_
    rw [proj_quotientBaseChangeComparison_assoc, hbc.proj_desc, Category.comp_id]
  · refine hbc.hom_ext ?_
    rw [← Category.assoc, hbc.proj_desc, proj_quotientBaseChangeComparison, Category.comp_id]

end QuotientComparison

/-! ## 5. Equivariance of the generic-fibre comparison -/

/-- **The canonical comparison of generic fibres `(𝓜_{O'})_{K'} ≅ 𝓜_K ×_K K'` is
equivariant.**

For every automorphism of the model over `Spec O`, the isomorphism `genericFibreBaseChangeIso`
of §1 of the round intertwines the generic fibre of its base change to `O'` with the
`K'`-base change of its generic fibre.  Applied to the prime-to-`p` action of
[Va3, 3.2.3 1)], this says that "the generic fibre of the base change" and "the base change of
the generic fibre" carry *the same* `G(𝔸_f^p)`-action. -/
theorem genericFibreBaseChangeIso_equivariant {f : M ⟶ baseScheme O} (a : AutOver f) :
    genericFibreMap (baseChangeAut B.baseMap f a).toHom (AutOver.toHom_over _) ≫
        (genericFibreBaseChangeIso B f).hom =
      (genericFibreBaseChangeIso B f).hom ≫
        (baseChangeAut B.genericMap (genericFibreStruct f) (genericAut f a)).toHom := by
  refine pullback.hom_ext ?_ ?_
  · refine genericFibre_hom_ext ?_ ?_ <;>
      simp [bcToModel, pullback.condition, genericFibreMap_proj_assoc, genericFibreMap_struct_assoc,
        baseChangeStruct, baseChangeProj]
  · simp [baseChangeStruct, genericFibreMap_struct]

/-- **The base change of the generic-fibre identification is equivariant.**

The transport of an action along an actual isomorphism `e : 𝓜_K ≅ X` of `K`-schemes commutes
with the base change to `K'`; this is the clause "`G(𝔸_f^p)`-equivariant isomorphism
`𝓜_L ⥲ Sh_H(G,X)_L`" of [Va3, 3.2.3 1)] surviving the base change. -/
theorem congrGenericBaseChange_equivariant {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    (e : genericFibre f ≅ X) (he : e.hom ≫ xK = genericFibreStruct f)
    (b : AutOver (genericFibreStruct f)) :
    (baseChangeAut B.genericMap (genericFibreStruct f) b).toHom ≫
        (congrGenericBaseChange B e he).hom =
      (congrGenericBaseChange B e he).hom ≫
        (baseChangeAut B.genericMap xK (conjAut e he b)).toHom := by
  refine pullback.hom_ext ?_ ?_ <;> simp

/-- **The generic action base changes** ([Va3, 3.2.3 1)] under [Va3, 3.2.3.3]).

The action induced on `X_{K'}` by the base-changed model and the base-changed generic-fibre
identification is *exactly* the `K'`-base change of the action induced on `X` by the model.
No new generic action is introduced by the base change. -/
theorem inducedGenericAction_baseChange {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    (e : genericFibre f ≅ X) (he : e.hom ≫ xK = genericFibreStruct f) (ρ : HeckeAction Γ f) :
    (baseChangeAut B.genericMap xK).comp (inducedGenericAction e he ρ) =
      inducedGenericAction (baseChangeGenericIso B e he) (baseChangeGenericIso_over B e he)
        (heckeBaseChangeOver B ρ) := by
  refine eq_inducedGenericAction _ _ _ _ (fun γ => ?_)
  show genericFibreMap ((baseChangeAut B.baseMap f) (ρ γ)).toHom (AutOver.toHom_over _) ≫
      (genericFibreBaseChangeIso B f).hom ≫ (congrGenericBaseChange B e he).hom = _
  rw [← Category.assoc, genericFibreBaseChangeIso_equivariant B (ρ γ), Category.assoc,
    congrGenericBaseChange_equivariant B e he]
  rfl

/-! ## 6. The Hecke-equivariant integral canonical model base change theorem -/

variable {T : HealthyRegularTestClass O} {T' : HealthyRegularTestClass O'}

/-- **§9: the Hecke-equivariant integral canonical model base change theorem**
([Va3, 3.2.3 1), 6)] under [Va3, 3.2.3.3 2)]).

Under exactly the hypotheses of `baseChange_isICM` — a cartesian base square and the
healthy-regular base-change theorem for the two test classes — the base change of an integral
canonical model is an integral canonical model over `O'`, **and** the base-changed
generic-fibre identification is equivariant for the base-changed prime-to-`p` action and the
base change of the generic action.  So the whole package of [Va3, 3.2.3 1)] base changes. -/
theorem equivariant_baseChange_isICM (hB : IsCartesian B)
    (HR : HealthyRegularBaseChangeTheorem T T' B) {f : M ⟶ baseScheme O}
    {xK : X ⟶ genericBase O} {e : genericFibre f ≅ X}
    (h : IsIntegralCanonicalModel T f xK e) (ρ : HeckeAction Γ f) :
    IsIntegralCanonicalModel T' (baseChangeStruct B f) (pullback.snd xK B.genericMap)
        (baseChangeGenericIso B e h.genericIso_over) ∧
      ∀ γ : Γ,
        genericFibreMap (heckeBaseChangeOver B ρ γ).toHom (AutOver.toHom_over _) ≫
            (baseChangeGenericIso B e h.genericIso_over).hom =
          (baseChangeGenericIso B e h.genericIso_over).hom ≫
            (baseChangeAut B.genericMap xK
              (inducedGenericAction e h.genericIso_over ρ γ)).toHom := by
  refine ⟨baseChange_isICM B hB HR h, fun γ => ?_⟩
  have := inducedGenericAction_baseChange B e h.genericIso_over ρ
  rw [show (baseChangeAut B.genericMap xK) (inducedGenericAction e h.genericIso_over ρ γ) =
    ((baseChangeAut B.genericMap xK).comp (inducedGenericAction e h.genericIso_over ρ)) γ from rfl,
    this]
  exact inducedGenericAction_equivariant _ _ _ γ

end VasiuICM.ICMBaseChange
