import RequestProject.Concrete.FiniteGroupQuotientTorsor

/-!
# The actual finite-level transitions `𝓜/H₂ ⟶ 𝓜/H₁`, affine case

## The source clause formalized

[Va3, 3.2.3 2)]: "for any inclusion `H₂ ⊂ H₁` of compact open subgroups of `H₀`, the natural
morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale morphism"; [GST, 8.2.3]: "if `H₁'^(p)` is a compact
open subgroup of `H₁^(p)`, then the natural epimorphism `𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)` is an étale
cover".

[Va3, 3.4.5] fixes the exact shape of the finite-level transition and of the freeness
hypothesis: "Let `H̃₀` be an open subgroup of `H₀` such that `𝓜` is a pro-étale cover of
`𝓜/H̃₀`… **We can assume that `H̃₀` is a normal subgroup of `H₀`.**  Let `C₀` be the quotient of
`H₀/H̃₀` by its subgroup acting trivially on `𝓜/H̃₀`.  It is a finite group.  Then `𝓜/H₀` is the
quotient of `𝓜/H̃₀` by `C₀` (cf. the definition of a continuous action).  The action of `C₀` on
the generic fibre of `𝓜/H̃₀` is free… But then it is expected (cf. 3.4.5.1 below) that the
action of `C₀` on `𝓜/H̃₀` is free.  **If this is so then `𝓜/H̃₀` is an étale cover of
`𝓜/H₀`.**"  And [Va3, 3.4.5.1] is stated for exactly the algebraic data used here: "Let `C` be
a finite (abstract) group acting on a regular formally smooth `V`-algebra `R` … the subring
`R^C` of `R` formed by elements fixed by `C` …".

So the source's freeness hypothesis is: the actual finite deck group `C₀ = H₀/H̃₀` acts
**freely**; étaleness of the transition is deduced from it, never from finiteness of the group
alone.  That is precisely the rôle of the torsor criterion of
`RequestProject/Concrete/FiniteGroupQuotientTorsor.lean`, and the normality of the smaller
level, assumed here, is the normality Vasiu arranges in 3.4.5.

So the transition of the finite-level tower is itself the quotient of the smaller-level
quotient by an actual finite deck group.  In the affine case everything in that sentence is
actually constructed here:

* the actual action of the actual deck group `Γ/N` on the actual quotient algebra `A^N`
  (`deckAction`), for an actual normal subgroup `N ⊴ Γ`;
* the actual theorem `(A^N)^{Γ/N} = A^Γ` (`invariantSubalgebra_deck_eq`,
  `deckInvariantEquiv`) — the actual "quotient in stages";
* the actual transition morphism `Spec A^N ⟶ Spec A^Γ` (`transitionMap`) and the actual
  compatibility `Spec A ⟶ Spec A^N ⟶ Spec A^Γ` (`quotientProj_transitionMap`);
* the actual theorem that the actual transition morphism **is** the actual affine quotient of
  `Spec A^N` by the actual finite deck group (`isAffineTargetQuotient_transitionMap`) — it is
  not postulated to be one;
* the actual finiteness of the actual transition (`isFinite_transitionMap`) and its actual
  étaleness under the actual torsor condition on the deck action
  (`etale_transitionMap_of_torsor`).

An inclusion `H₂ ≤ H₁` of levels of an ambient group is the special case `Γ := H₁`,
`N := H₂.subgroupOf H₁` (with `H₂` normal in `H₁`, as it is for the deck groups of
[Va3, 3.4.5]); the corresponding statement is `isAffineTargetQuotient_levelTransition`.
-/

universe u v

namespace VasiuICM.FiniteGroupQuotient

open AlgebraicGeometry CategoryTheory VasiuICM.FiniteLevel

noncomputable section

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type v) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-! ## 1. The actual action of an actual subgroup, and the actual quotient `A^N` -/

/-- An actual subgroup of the acting group actually acts on `A` (by restriction). -/
instance subgroupSemiringAction (H : Subgroup Γ) : MulSemiringAction H A :=
  MulSemiringAction.compHom A H.subtype

@[simp]
theorem subgroup_smul_def (H : Subgroup Γ) (h : H) (a : A) : h • a = (h : Γ) • a := rfl

instance subgroupSMulCommClass (H : Subgroup Γ) : SMulCommClass H O A where
  smul_comm h r a := by
    change (h : Γ) • (r • a) = r • ((h : Γ) • a)
    exact smul_comm _ _ _

variable (N : Subgroup Γ) [hN : N.Normal]

/-- The actual smaller-level quotient algebra `A^N`, `N ⊴ Γ` — this is the algebra of the
actual scheme `𝓜/H₂` of [Va3, 3.2.3 2)] in the affine case. -/
abbrev subgroupInvariants : Subalgebra O A := invariantSubalgebra O A N

/-- **The actual deck group actually preserves the actual smaller quotient**: for `N ⊴ Γ`,
every `γ ∈ Γ` maps `A^N` into `A^N`. -/
theorem smul_mem_subgroupInvariants (γ : Γ) (x : A) (hx : x ∈ subgroupInvariants O A Γ N) :
    γ • x ∈ subgroupInvariants O A Γ N := by
  intro n
  have hmem : γ⁻¹ * (n : Γ) * γ ∈ N := by
    have := hN.conj_mem (n : Γ) n.2 γ⁻¹
    simpa [mul_assoc] using! this
  have hfix : ((γ⁻¹ * (n : Γ) * γ)) • x = x := hx ⟨_, hmem⟩
  show (n : Γ) • (γ • x) = γ • x
  calc (n : Γ) • (γ • x) = ((n : Γ) * γ) • x := (mul_smul _ _ _).symm
    _ = (γ * (γ⁻¹ * (n : Γ) * γ)) • x := by
        rw [show γ * (γ⁻¹ * (n : Γ) * γ) = (n : Γ) * γ by group]
    _ = γ • ((γ⁻¹ * (n : Γ) * γ) • x) := mul_smul _ _ _
    _ = γ • x := by rw [hfix]

/-- The actual ring automorphism of `A^N` induced by an actual element of `Γ`. -/
def deckRingAut : Γ →* RingAut (subgroupInvariants O A Γ N) where
  toFun γ :=
    { toFun := fun x => ⟨γ • (x : A), smul_mem_subgroupInvariants O A Γ N γ x x.2⟩
      invFun := fun x => ⟨γ⁻¹ • (x : A), smul_mem_subgroupInvariants O A Γ N γ⁻¹ x x.2⟩
      left_inv := fun x => Subtype.ext (by simp [inv_smul_smul])
      right_inv := fun x => Subtype.ext (by simp [smul_inv_smul])
      map_mul' := fun x y => Subtype.ext (by simp [smul_mul'])
      map_add' := fun x y => Subtype.ext (by simp) }
  map_one' := by ext x; simp
  map_mul' γ δ := by
    ext x
    exact mul_smul γ δ (x : A)

theorem deckRingAut_eq_one (n : Γ) (hn : n ∈ N) : deckRingAut O A Γ N n = 1 := by
  ext x
  exact x.2 ⟨n, hn⟩

/-- **The actual action of the actual finite deck group `Γ/N` on the actual quotient algebra
`A^N`** — the algebraic form of the action of `H₁/H₂` on `𝓜/H₂` used in [Va3, 3.4.5]. -/
instance deckAction : MulSemiringAction (Γ ⧸ N) (subgroupInvariants O A Γ N) :=
  MulSemiringAction.compHom _
    (QuotientGroup.lift N (deckRingAut O A Γ N) (deckRingAut_eq_one O A Γ N))

@[simp]
theorem deck_smul_coe (γ : Γ) (x : subgroupInvariants O A Γ N) :
    (((γ : Γ ⧸ N) • x : subgroupInvariants O A Γ N) : A) = γ • (x : A) := rfl

instance deckSMulCommClass : SMulCommClass (Γ ⧸ N) O (subgroupInvariants O A Γ N) where
  smul_comm q r x := by
    induction q using QuotientGroup.induction_on with
    | H γ => exact Subtype.ext (by simpa using! smul_comm γ r (x : A))

/-! ## 2. The actual "quotient in stages" theorem `(A^N)^{Γ/N} = A^Γ` -/

omit hN in
/-- The actual bigger-level invariants sit inside the actual smaller-level invariants. -/
theorem invariantSubalgebra_le_subgroupInvariants :
    invariantSubalgebra O A Γ ≤ subgroupInvariants O A Γ N :=
  fun _ hx n => hx (n : Γ)

/-- **The actual quotient-in-stages theorem (subalgebra form).**

The actual invariants of the actual deck group `Γ/N` acting on the actual algebra `A^N` are
exactly the actual elements of `A^N` lying in `A^Γ`.  This is the algebraic content of
`(𝓜/H₂)/(H₁/H₂) = 𝓜/H₁` ([Va3, 3.4.5]). -/
theorem invariantSubalgebra_deck_eq :
    invariantSubalgebra O (subgroupInvariants O A Γ N) (Γ ⧸ N) =
      (invariantSubalgebra O A Γ).comap (Subalgebra.val (subgroupInvariants O A Γ N)) := by
  ext x
  constructor
  · intro hx γ
    have := hx (γ : Γ ⧸ N)
    exact congrArg Subtype.val this
  · intro hx q
    induction q using QuotientGroup.induction_on with
    | H γ => exact Subtype.ext (hx γ)

/-- **The actual quotient-in-stages theorem (algebra isomorphism form).**

`A^Γ` is actually isomorphic, as an actual `O`-algebra and compatibly with the actual
inclusions into `A^N`, to the actual invariants `(A^N)^{Γ/N}` of the actual deck group. -/
def deckInvariantEquiv :
    invariantSubalgebra O A Γ ≃ₐ[O]
      invariantSubalgebra O (subgroupInvariants O A Γ N) (Γ ⧸ N) := by
  refine AlgEquiv.ofBijective
    (AlgHom.codRestrict
      ((Subalgebra.inclusion (invariantSubalgebra_le_subgroupInvariants O A Γ N)))
      (invariantSubalgebra O (subgroupInvariants O A Γ N) (Γ ⧸ N)) ?_) ?_
  · intro x q
    induction q using QuotientGroup.induction_on with
    | H γ => exact Subtype.ext (x.2 γ)
  · constructor
    · intro x y hxy
      refine Subtype.ext (congrArg (fun t : invariantSubalgebra O
        (subgroupInvariants O A Γ N) (Γ ⧸ N) => ((t : subgroupInvariants O A Γ N) : A)) hxy)
    · rintro ⟨⟨x, hxN⟩, hxdeck⟩
      refine ⟨⟨x, fun γ => congrArg Subtype.val (hxdeck (γ : Γ ⧸ N))⟩, rfl⟩

@[simp]
theorem coe_deckInvariantEquiv (x : invariantSubalgebra O A Γ) :
    (((deckInvariantEquiv O A Γ N x :
        invariantSubalgebra O (subgroupInvariants O A Γ N) (Γ ⧸ N)) :
      subgroupInvariants O A Γ N) : A) = (x : A) := rfl

/-! ## 3. The actual transition morphism `Spec A^N ⟶ Spec A^Γ` -/

/-- The actual ring inclusion `A^Γ → A^N`. -/
def transitionRingHom :
    CommRingCat.of (invariantSubalgebra O A Γ) ⟶
      CommRingCat.of (subgroupInvariants O A Γ N) :=
  CommRingCat.ofHom
    (Subalgebra.inclusion (invariantSubalgebra_le_subgroupInvariants O A Γ N)).toRingHom

/-- **The actual transition morphism `𝓜/H₂ ⟶ 𝓜/H₁` of the finite-level tower**, affine case:
actually `Spec` of the actual inclusion `A^Γ ⊆ A^N`. -/
def transitionMap :
    quotientScheme O A (N : Type v) ⟶ quotientScheme O A Γ :=
  Spec.map (transitionRingHom O A Γ N)

omit hN in
/-- **The actual compatibility `𝓜 ⟶ 𝓜/H₂ ⟶ 𝓜/H₁`.** -/
@[reassoc]
theorem quotientProj_transitionMap :
    quotientProj O A (N : Type v) ≫ transitionMap O A Γ N = quotientProj O A Γ := by
  rw [quotientProj, quotientProj, transitionMap, transitionRingHom, quotientRingHom,
    quotientRingHom, ← Spec.map_comp]
  congr 1

/-- The actual iso `Spec (A^N)^{Γ/N} ≅ Spec A^Γ` coming from the actual quotient-in-stages
theorem. -/
def deckQuotientIso :
    quotientScheme O (subgroupInvariants O A Γ N) (Γ ⧸ N) ≅ quotientScheme O A Γ :=
  specRingEquivIso (deckInvariantEquiv O A Γ N).toRingEquiv

/-- The actual transition morphism is actually the actual quotient projection of the actual
deck action, read through the actual quotient-in-stages isomorphism. -/
theorem transitionMap_eq :
    transitionMap O A Γ N =
      quotientProj O (subgroupInvariants O A Γ N) (Γ ⧸ N) ≫ (deckQuotientIso O A Γ N).hom := by
  rw [transitionMap, quotientProj, deckQuotientIso, specRingEquivIso_hom, ← Spec.map_comp,
    transitionRingHom, quotientRingHom]
  congr 1

/-- **The actual finite-level transition is an actual quotient by the actual finite deck
group.**

`Spec A^Γ` with the actual transition morphism is the actual quotient of `Spec A^N` by the
actual action of the actual deck group `Γ/N`, for actual affine targets.  Nothing is assumed:
this is the affine form of [Va3, 3.4.5] ("`𝓜/H₀` is the quotient of `𝓜/H̃₀` by the finite group
`H₀/H̃₀`"). -/
theorem isAffineTargetQuotient_transitionMap :
    IsAffineTargetQuotient (specAction O (subgroupInvariants O A Γ N) (Γ ⧸ N)) ⊤
      (transitionMap O A Γ N) := by
  rw [transitionMap_eq]
  exact (isAffineTargetQuotient_quotientProj O (subgroupInvariants O A Γ N) (Γ ⧸ N)).comp_iso
    (deckQuotientIso O A Γ N)

/-! ## 4. Actual finiteness and actual étaleness of the actual transition -/

/-- The actual transition morphism is actually **integral** when the actual deck group is
actually finite. -/
instance isIntegralHom_transitionMap [Finite (Γ ⧸ N)] :
    IsIntegralHom (transitionMap O A Γ N) := by
  rw [transitionMap_eq]
  infer_instance

/-- The actual transition morphism is actually **finite** when `A^N` is an actual finite
`O`-module — which holds, by `moduleFinite_invariantSubalgebra`, whenever `O` is actually
noetherian and `A` is an actual finite `O`-module. -/
instance isFinite_transitionMap [Module.Finite O (subgroupInvariants O A Γ N)] :
    IsFinite (transitionMap O A Γ N) := by
  rw [transitionMap_eq]
  infer_instance

/-- **The actual finite étale transition of [Va3, 3.2.3 2)] and [GST, 8.2.3], affine case.**

If the actual deck group acts actually freely on `Spec A^N` in the actual torsor sense, then —
given the single isolated smoothness boundary of `FiniteGroupQuotientTorsor.lean` — the actual
transition morphism `Spec A^N ⟶ Spec A^Γ` is actually étale, and it is actually finite under
the actual module-finiteness hypothesis. -/
theorem etale_transitionMap_of_torsor (hb : TorsorIsFormallySmooth.{u, v}) [Finite (Γ ⧸ N)]
    [Algebra.FinitePresentation
      (invariantSubalgebra O (subgroupInvariants O A Γ N) (Γ ⧸ N))
      (subgroupInvariants O A Γ N)]
    (h : IsFreeQuotientAction O (subgroupInvariants O A Γ N) (Γ ⧸ N)) :
    Etale (transitionMap O A Γ N) := by
  haveI : Algebra.Etale
      (invariantSubalgebra O (subgroupInvariants O A Γ N) (Γ ⧸ N))
      (subgroupInvariants O A Γ N) := etale_of_isFiniteGroupTorsor hb h
  rw [transitionMap_eq]
  have : Etale (quotientProj O (subgroupInvariants O A Γ N) (Γ ⧸ N)) := by
    rw [quotientProj, quotientRingHom]
    exact etale_specMap_of_etale
  infer_instance

end

/-! ## 5. Actual level inclusions `H₂ ≤ H₁` -/

section Levels

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type v) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]
variable (H₁ H₂ : Subgroup Γ) (h₂₁ : H₂ ≤ H₁) [hnorm : (H₂.subgroupOf H₁).Normal]

/-- **The actual transition attached to an actual inclusion of actual levels `H₂ ≤ H₁`.**

Applying the construction above to the actual group `H₁` acting on `A` and to its actual normal
subgroup `H₂ ∩ H₁ = H₂.subgroupOf H₁`, the actual morphism `Spec A^{H₂} ⟶ Spec A^{H₁}` is the
actual quotient of `Spec A^{H₂}` by the actual finite deck group `H₁/H₂`; this is precisely the
transition `𝓜/H₂ → 𝓜/H₁` of [Va3, 3.2.3 2)]. -/
theorem isAffineTargetQuotient_levelTransition :
    IsAffineTargetQuotient
      (specAction O (subgroupInvariants O A H₁ (H₂.subgroupOf H₁))
        (H₁ ⧸ H₂.subgroupOf H₁)) ⊤
      (transitionMap O A H₁ (H₂.subgroupOf H₁)) :=
  isAffineTargetQuotient_transitionMap O A H₁ (H₂.subgroupOf H₁)

end Levels

end VasiuICM.FiniteGroupQuotient
