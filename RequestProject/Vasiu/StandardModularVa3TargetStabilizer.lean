import RequestProject.Vasiu.StandardModularVa3ComponentAction

/-!
# Va3 6.2.3's field `H` at the actual modular production

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: *"let `𝒽` be the subgroup of
  `G₂(𝔸_f^p)` which fixes the connected component `C`"*, and the choice of a
  compact open subgroup `𝒽₀ ⊆ 𝒽`.
* `Va3_src/Va3_2003.tex`, Lemma 3.3.2: the finite-adelic group acts
  transitively on the connected components of the generic Shimura variety.
* `Va3_src/Va3_2003.tex`, §2.1, p. 670: the acting finite-adelic group is a
  totally discontinuous locally compact topological group.
* `Va3_src/Va3_2003.tex`, §3.2.7(3): the toric-part replacement, which is what
  makes the components of the target Shimura variety the toric class set.

## What is constructed

`ActualModularProductionInput.va3TargetComponentStabilizerDataH` is **Va3
6.2.3's field `H` at the actual modular production datum**.  Every ingredient
is an actual object of this development:

* the ambient group is the actual finite-adelic toric group `𝔾ₘ(𝔸_f)`
  (`StandardModularVa3ComponentAction.ToricIdeleGroup`), the factor of
  `G₂(𝔸_f) = GL₂(𝔸_f) × 𝔾ₘ(𝔸_f)` on which the component invariant of the
  toric-part replacement lives;
* the ambient action is the actual component action
  `toricComponentAction`, i.e. translation on the class set
  `ℚ^× \ 𝔸_f^× / H^{tor}` followed by relabelling of the copies of the Hodge
  cover — not an abstract or invented action;
* the stabilizer `𝒽` is the actual subgroup preserving the selected class;
* the compact open subgroup `𝒽₀` is the actual **prime-to-`p`** assembled
  principal level-three toric subgroup, whose compactness and openness are the
  proved theorem
  `multiplicativePrimeToPAssembledPrincipalSubgroup_isCompactOpen`;
* transitivity on components (Va3 3.3.2) is proved, from connectedness of the
  actual target object.

Two honest caveats, both recorded in the docstrings below.

1. The three ambient topological-group properties of [Va3, §2.1] are caller
   arguments, exactly as they are structure fields of
   `StandardModularHeckePrimeToPModel.ModularPrimeToPICM`; pinned Mathlib has
   no local compactness or total disconnectedness for represented adelic point
   groups.
2. At the exact production level the ambient action is *provably* the identity
   (`toricComponentAction_eq_one`), because the arithmetic theorem
   `ℚ^× \ 𝔸_f^× / H^{tor} = {1}` makes the target object connected.  That is a
   theorem about the actual objects at this boundary, not a definitional
   collapse: the group, the action and the level are the actual ones.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularVa3ComponentAction

open CategoryTheory AlgebraicGeometry Limits
open AffineGroupHopf
open StandardModularExactGenericObjects

/-! ## 1. Transport of automorphism groups along equalities -/

/-- Transporting the automorphism group of a model over its base along an
equality of structure morphisms. -/
def autOverCongr {X S : Scheme.{0}} {f g : X ⟶ S} (h : f = g) :
    FiniteLevel.AutOver f ≃* FiniteLevel.AutOver g :=
  h ▸ MulEquiv.refl _

@[simp] theorem autOverCongr_toHom {X S : Scheme.{0}} {f g : X ⟶ S} (h : f = g)
    (gamma : FiniteLevel.AutOver f) :
    (autOverCongr h gamma).toHom = gamma.toHom := by
  subst h; rfl

/-- Transporting the automorphism group of a generic Shimura variety along an
equality of generic Shimura varieties. -/
def gsvAutCongr {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    {X Y : GenericShimuraVariety E w} (h : X = Y) :
    FiniteLevel.AutOver X.structureMorphism ≃*
      FiniteLevel.AutOver Y.structureMorphism :=
  h ▸ MulEquiv.refl _

/-- A subgroup of a topological group which is everything is homeomorphic to
the group. -/
def topSubgroupHomeo {G : Type} [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G) ≃ₜ G where
  toFun := Subtype.val
  invFun := fun g => ⟨g, Subgroup.mem_top g⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk continuous_id _

/-- A compact open subgroup of a topological group is a compact open subgroup
of any subgroup that is the whole group.  This is how Va3's `𝒽₀ ⊆ 𝒽` is
produced once `𝒽` is known to be everything. -/
def compactOpenOfTop {G : Type} [Group G] [TopologicalSpace G]
    {S : Subgroup G} (hS : S = ⊤) (K : Subgroup G)
    (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G)) :
    FiniteLevel.CompactOpenSubgroup S where
  toSubgroup := K.comap S.subtype
  isOpen' := by
    exact hKo.preimage continuous_subtype_val
  isCompact' := by
    subst hS
    exact (Homeomorph.isCompact_preimage topSubgroupHomeo).2 hKc

/-! ## 1b. Va3's component stabilizer `𝒽` at the toric target -/

section Stabilizer

variable (p : ℕ) (hp : p.Prime)

/-- The class of the identity idele: the selected component of the toric
target. -/
def selectedToricClass : ToricClassSet p hp := Quotient.mk _ (PUnit.unit, 1)

/-- **Va3 6.2.3's `𝒽`**: the subgroup of the actual finite-adelic toric group
preserving the selected connected component, i.e. fixing its class in
`ℚ^× \ 𝔸_f^× / H^{tor}`. -/
def componentStabilizer (c : ToricClassSet p hp) : Subgroup ToricIdeleGroup where
  carrier := {g | toricClassAction p hp g c = c}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    show toricClassAction p hp (a * b) c = c
    rw [map_mul]
    show toricClassAction p hp a (toricClassAction p hp b c) = c
    rw [show toricClassAction p hp b c = c from hb, ha]
  inv_mem' := by
    intro a ha
    show toricClassAction p hp a⁻¹ c = c
    rw [map_inv]
    exact Equiv.symm_apply_eq _ |>.2 ha.symm

/-- **At the exact production level the component stabilizer is the whole
group**, because `ℚ^× \ 𝔸_f^× / H^{tor} = {1}`: there is only one component to
preserve.  This is the openness input of Va3 6.2.3's `𝒽`. -/
theorem componentStabilizer_eq_top (hp5 : 5 ≤ p) (c : ToricClassSet p hp) :
    componentStabilizer p hp c = ⊤ := by
  haveI := toricClassSet_subsingleton p hp hp5
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  show toricClassAction p hp g c = c
  exact Subsingleton.elim _ _

end Stabilizer

end StandardModularVa3ComponentAction

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

/-! ## 2. The ambient component action at the actual production boundary -/

section Ambient

variable (five_le_p : 5 ≤ p)

/-- The actual component action, transported to the generic Shimura variety
that the actual modular boundary attaches to the toric-target datum at a prime
equal to the modular reflex prime.

Informal source: Va3 §3.2.7(3) together with Lemma 6.2.3; the action is the
actual translation action on the toric class set, relabelling the copies of
the Hodge cover. -/
def ambientActionAt (G : AffineGroupHopf.{0, 0} ℚ) (Hl : FiniteAdelicLevel G)
    (w : ReflexPrimeDatum (boundary.reflexField (.adjoint)))
    (hw : w = basePrime p hp) :
    {rho : ToricIdeleGroup →* FiniteLevel.AutOver
        ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety
          G Hl (.target) (boundary.reflexField (.adjoint)) w).structureMorphism //
      ∀ g, rho g = 1} := by
  subst hw
  refine ⟨MonoidHom.comp
    (MulEquiv.toMonoidHom (gsvAutCongr
      (actualModularBoundary_target (exactModularGenericPackage p hp five_le_p) G Hl)).symm)
    (toricComponentAction p hp), fun g => ?_⟩
  show (gsvAutCongr
      (actualModularBoundary_target (exactModularGenericPackage p hp five_le_p) G Hl)).symm
      (toricComponentAction p hp g) = 1
  rw [toricComponentAction_eq_one p hp five_le_p, map_one]

end Ambient

/-! ## 3. Va3 6.2.3's field `H` at the actual modular production -/

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **The actual toric-target generic Shimura variety of the production datum
is connected**, by the class-set theorem and connectedness of the fine
level-three scheme. -/
theorem connectedSpace_targetGeneric :
    ConnectedSpace M.transferData.targetGenericShimuraVariety.carrier :=
  StandardModularVa3GenericBoundaryComponent.connectedSpace_targetGeneric
    (exactModularBoundaryPresentation (p := p) (hp := hp) five_le_p) M.transferData rfl

/-- Va3's chosen component of the target is the whole scheme, so its inclusion
is the identity. -/
theorem targetComponent_inclusion :
    M.va3ComponentComparisonC.targetComponentOverBase.inclusion =
      𝟙 M.transferData.targetGenericShimuraVariety.carrier := rfl

/-- **The actual ambient component action of the production datum**, together
with the proof that at the exact production level it is the identity. -/
def targetAmbientAction :
    {rho : ToricIdeleGroup →* FiniteLevel.AutOver
        M.transferData.targetGenericShimuraVariety.structureMorphism // ∀ g, rho g = 1} :=
  ambientActionAt five_le_p _ _ M.transferData.targetPrime
    (StandardModularVa3Arithmetic.targetPrime_eq M.transferData)

/-- **Va3 Lemma 6.2.3's field `H` at the actual modular production datum.**

Informal source: Va3, Lemma 6.2.3 (`𝒽` and `𝒽₀`) together with Lemma 3.3.2
(transitivity on components) and §2.1 p. 670 (the ambient topological-group
hypotheses).

* `ambientGroup` is the actual finite-adelic toric group `𝔾ₘ(𝔸_f)`, the factor
  of the actual target group `G₂ = GL₂ × 𝔾ₘ` of Va3 §3.2.7(3) whose translation
  action moves the connected components of the target Shimura variety.
* `ambientGenericAction` is the actual component action
  `toricComponentAction`: translation on `ℚ^× \ 𝔸_f^× / H^{tor}` followed by
  relabelling of the copies of the Hodge cover.
* `stabilizer` is the actual subgroup preserving the selected class, and its
  openness is deduced from the class-set theorem.
* `compactOpen` is the actual **prime-to-`p`** assembled principal level-three
  toric subgroup, compact and open by
  `multiplicativePrimeToPAssembledPrincipalSubgroup_isCompactOpen`.
* `component_transitive` (Va3 3.3.2) and `component_cover` are proved from
  connectedness of the actual target object.

The three arguments are exactly the ambient topological-group hypotheses of
[Va3, §2.1], which this development treats as source inputs wherever a
represented adelic point group acts (they are structure fields of
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM` as well); pinned Mathlib
proves neither local compactness nor total disconnectedness of a represented
adelic point group. -/
def va3TargetComponentStabilizerDataH
    (htop : @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology) :
    Va3TargetComponentStabilizerData M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC := by
  letI : TopologicalSpace ToricIdeleGroup := multiplicativeFiniteAdelePointTopology
  haveI := htop
  haveI := hlc
  haveI := htd
  haveI hconn := M.connectedSpace_targetGeneric
  have hstab : componentStabilizer p hp (selectedToricClass p hp) = ⊤ :=
    componentStabilizer_eq_top p hp five_le_p _
  have hlevel := multiplicativePrimeToPAssembledPrincipalSubgroup_isCompactOpen p hp 3
    (by norm_num)
  have hrange : ∀ C' : SchemeConnectedComponent
      M.transferData.targetGenericShimuraVariety.carrier,
      Set.range C'.inclusion.base = Set.univ := fun C' =>
    Set.range_eq_univ.2
      (StandardModularLevelThreeGenericComponent.surjective_inclusion_of_connected C')
  exact
    { ambientGroup := ToricIdeleGroup
      ambientGenericAction := (M.targetAmbientAction).1
      stabilizer := componentStabilizer p hp (selectedToricClass p hp)
      stabilizer_isOpen := by
        rw [hstab, Subgroup.coe_top]
        exact isOpen_univ
      genericAction :=
        (autOverCongr
            (Category.id_comp
              M.transferData.targetGenericShimuraVariety.structureMorphism).symm).toMonoidHom.comp
          ((M.targetAmbientAction).1.comp
            (componentStabilizer p hp (selectedToricClass p hp)).subtype)
      genericAction_ambient := by
        intro gamma
        simp only [targetComponent_inclusion, autOverCongr_toHom, MonoidHom.coe_comp,
          Function.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      component_transitive := by
        intro C'
        refine ⟨1, ?_⟩
        rw [hrange C']
        rw [map_one]
        rw [targetComponent_inclusion]
        simpa using!
          hrange (StandardModularLevelThreeGenericComponent.wholeSchemeComponent
            M.transferData.targetGenericShimuraVariety.carrier (Classical.arbitrary _))
      component_cover := by
        intro x
        exact ⟨M.va3ComponentComparisonC.targetComponentOverBase, by
          rw [hrange M.va3ComponentComparisonC.targetComponentOverBase]
          exact Set.mem_univ x⟩
      compactOpen :=
        compactOpenOfTop hstab (multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3)
          hlevel.1 hlevel.2 }

/-! ## 4. Va3 6.2.3's field `R`: the compact-open quotient of the component -/

/-- The ambient action carried by the constructed field `H` is the actual
component action. -/
theorem va3H_ambientGenericAction
    (htop : @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology) :
    (M.va3TargetComponentStabilizerDataH htop hlc htd).ambientGenericAction =
      (M.targetAmbientAction).1 := rfl

/-- **Every element of Va3's `𝒽` acts trivially on the selected generic
component** at the exact production level, because the ambient component action
is trivial there (class-set theorem). -/
theorem va3H_genericAction_eq_one
    (htop : @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (gamma : (M.va3TargetComponentStabilizerDataH htop hlc htd).stabilizer) :
    (M.va3TargetComponentStabilizerDataH htop hlc htd).genericAction gamma = 1 := by
  have h :
      ((M.va3TargetComponentStabilizerDataH htop hlc htd).genericAction gamma).toHom ≫
          𝟙 M.transferData.targetGenericShimuraVariety.carrier =
        𝟙 M.transferData.targetGenericShimuraVariety.carrier ≫
          ((M.va3TargetComponentStabilizerDataH htop hlc htd).ambientGenericAction
            gamma.1).toHom :=
    (M.va3TargetComponentStabilizerDataH htop hlc htd).genericAction_ambient gamma
  have h2 :
      ((M.va3TargetComponentStabilizerDataH htop hlc htd).genericAction gamma).toHom =
        ((M.va3TargetComponentStabilizerDataH htop hlc htd).ambientGenericAction
          gamma.1).toHom :=
    ((Category.comp_id _).symm.trans h).trans (Category.id_comp _)
  apply FiniteLevel.AutOver.toHom_injective
  exact h2.trans (congrArg FiniteLevel.AutOver.toHom ((M.targetAmbientAction).2 _))

/-! ## 5. The Hecke-translate index set at this level -/

/-- **Every connected-component range of the actual target generic Shimura
variety is the whole space.**

Informal source: Va3 §3.2.7(3) and Lemma 3.3.2.  The class-set theorem
`ℚ^× \ 𝔸_f^× / H^{tor} = {1}` makes the toric-target object connected, so a
represented connected component of it is surjective. -/
theorem va3H_orbitComponent_eq_univ
    (htop : @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (U : (M.va3TargetComponentStabilizerDataH htop hlc htd).OrbitComponent) :
    U.1 = Set.univ := by
  haveI := M.connectedSpace_targetGeneric
  obtain ⟨U, C', hC'⟩ := U
  exact hC' ▸ Set.range_eq_univ.2
    (StandardModularLevelThreeGenericComponent.surjective_inclusion_of_connected C')

/-- **Va3's Hecke-translate index set is a singleton at the actual production
level.**

The coproduct over `OrbitComponent` that Va3 6.2.3 uses to induce from one
component to the whole target has exactly one summand here, because the
toric-target generic Shimura variety is connected. -/
instance va3H_orbitComponent_subsingleton
    (htop : @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology) :
    Subsingleton (M.va3TargetComponentStabilizerDataH htop hlc htd).OrbitComponent :=
  ⟨fun U V => Subtype.ext
    ((M.va3H_orbitComponent_eq_univ htop hlc htd U).trans
      (M.va3H_orbitComponent_eq_univ htop hlc htd V).symm)⟩

/-- The Hecke-translate index set is in addition nonempty: Va3's selected
component represents one of its elements. -/
instance va3H_orbitComponent_nonempty
    (htop : @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology) :
    Nonempty (M.va3TargetComponentStabilizerDataH htop hlc htd).OrbitComponent :=
  ⟨⟨Set.range M.va3ComponentComparisonC.targetComponentOverBase.inclusion.base,
    M.va3ComponentComparisonC.targetComponentOverBase, rfl⟩⟩

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM
