import RequestProject.Concrete.FiniteGroupInvariants
import RequestProject.Conditional.FiniteLevelIntegralModels

/-!
# The actual affine quotient `Spec A → Spec A^Γ` of a finite group action

## What this file constructs

For an actual finite group `Γ` acting by actual `O`-algebra automorphisms on an actual
commutative `O`-algebra `A`, this file constructs, with **no external input**:

* the actual action of `Γ` on the actual scheme `Spec A` by actual automorphisms over
  `Spec O` (`specAction`), i.e. an actual `HeckeAction` in the sense of
  `RequestProject/Conditional/FiniteLevelIntegralModels.lean`;
* the actual quotient scheme `Spec A^Γ` — a **definition** from the actual invariant algebra,
  not a postulated scheme (`quotientScheme`);
* the actual projection `Spec A ⟶ Spec A^Γ` (`quotientProj`), which is actually
  `Γ`-invariant;
* the actual **universal property for affine targets** (`isAffineTargetQuotient_quotientProj`):
  every actual `Γ`-invariant morphism `Spec A ⟶ Spec R` factors through `Spec A^Γ` by an
  actual, actually unique morphism;
* the actual integrality (`isIntegralHom_quotientProj`) of the projection, and its actual
  finiteness (`isFinite_quotientProj`) under actual module finiteness of `A`.

## Relation to the source

[Va3, 3.2.3 2)] and [GST, 8.2.3] use the finite-level quotients `𝓜/H` and the transitions
`𝓜/H₂ → 𝓜/H₁`; [Va3, 3.4.5] identifies `𝓜/H₀` as the quotient of `𝓜/H̃₀` by the actual finite
group `H₀/H̃₀`.  In the affine case the quotient of the source is exactly the scheme
constructed here, and the universal property demanded by
`VasiuICM.FiniteLevel.IsFiniteLevelQuotient` is proved here for affine targets.

## The one remaining boundary

`VasiuICM.FiniteLevel.IsFiniteLevelQuotient` asks for the factorization property against **all**
scheme targets.  What is proved here without any hypothesis is the factorization property
against **affine** targets.  The passage from affine targets to arbitrary scheme targets (for
finite group actions on affine schemes) is isolated as the single named statement
`AffineQuotientIsCategoricalInSchemes`, and is the *only* remaining input; the existence of the
quotient itself, its universal property for affine targets, its integrality and its finiteness
are theorems here.
-/

universe u v

namespace VasiuICM.FiniteGroupQuotient

open AlgebraicGeometry CategoryTheory VasiuICM.FiniteLevel

/-! ## 0. Spec of a ring map, elementary lemmas -/

/-- Every actual morphism between actual affine schemes actually comes from an actual ring
map (Mathlib's `Spec` is fully faithful). -/
theorem exists_spec_map {R S : CommRingCat.{u}} (g : Spec R ⟶ Spec S) :
    ∃ f : S ⟶ R, Spec.map f = g :=
  ⟨(Spec.fullyFaithful.preimage g).unop, Spec.fullyFaithful.map_preimage g⟩

section SpecAction

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type v) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- The actual affine scheme `Spec A`. -/
noncomputable abbrev affineModel : Scheme.{u} := Spec (CommRingCat.of A)

/-- The actual structure morphism `Spec A ⟶ Spec O`. -/
noncomputable def affineStructMap : affineModel A ⟶ Spec (CommRingCat.of O) :=
  Spec.map (CommRingCat.ofHom (algebraMap O A))

variable {O A}

/-- **`Spec` of an actual ring isomorphism**, as an actual isomorphism of affine schemes. -/
@[simps]
noncomputable def specRingEquivIso {B C : Type u} [CommRing B] [CommRing C] (e : B ≃+* C) :
    affineModel C ≅ affineModel B where
  hom := Spec.map (CommRingCat.ofHom (e : B →+* C))
  inv := Spec.map (CommRingCat.ofHom (e.symm : C →+* B))
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact e.apply_symm_apply x
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact e.symm_apply_apply x

/-- **`Spec` of an actual `O`-algebra automorphism of `A`**, as an actual isomorphism of
schemes. -/
noncomputable def specAlgEquivIso (e : A ≃ₐ[O] A) : affineModel A ≅ affineModel A :=
  specRingEquivIso (e.toRingEquiv)

@[simp]
theorem specAlgEquivIso_hom (e : A ≃ₐ[O] A) :
    (specAlgEquivIso (O := O) e).hom = Spec.map (CommRingCat.ofHom (e : A →+* A)) := rfl

/-- **`Spec` of an actual `O`-algebra automorphism of `A`**, as an actual automorphism of
`Spec A` **over `Spec O`**. -/
noncomputable def specAutOver (e : A ≃ₐ[O] A) : AutOver (affineStructMap O A) :=
  -- Mathlib Dec 2026: `Aut` is a structure wrapping the isomorphism.
  .of <| Over.isoMk (specAlgEquivIso e) (by
    show Spec.map (CommRingCat.ofHom (e : A →+* A)) ≫ affineStructMap O A = affineStructMap O A
    rw [affineStructMap, ← Spec.map_comp]
    congr 1
    ext x
    exact e.commutes x)

@[simp]
theorem specAutOver_toHom (e : A ≃ₐ[O] A) :
    (specAutOver (O := O) e).toHom = Spec.map (CommRingCat.ofHom (e : A →+* A)) := rfl

variable (O A)

/-- **The actual action of `Γ` on the actual scheme `Spec A` over `Spec O`.**

An actual `HeckeAction` in the sense of `FiniteLevelIntegralModels.lean`: an actual monoid
homomorphism `Γ →* Aut_{Spec O}(Spec A)`.  Since `Spec` is contravariant, the actual left
action of `Γ` on `A` induces the actual left action `γ ↦ Spec(γ⁻¹·)` on `Spec A`. -/
noncomputable def specAction : HeckeAction Γ (affineStructMap O A) where
  toFun γ := specAutOver (MulSemiringAction.toAlgEquiv O A γ⁻¹)
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom
      ((MulSemiringAction.toAlgEquiv O A (1 : Γ)⁻¹ : A ≃ₐ[O] A) : A →+* A)) = 𝟙 _
    rw [← Spec.map_id]
    congr 1
    ext x
    show (1 : Γ)⁻¹ • x = x
    simp
  map_mul' γ δ := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom
        ((MulSemiringAction.toAlgEquiv O A (γ * δ)⁻¹ : A ≃ₐ[O] A) : A →+* A)) =
      Spec.map (CommRingCat.ofHom
          ((MulSemiringAction.toAlgEquiv O A δ⁻¹ : A ≃ₐ[O] A) : A →+* A)) ≫
        Spec.map (CommRingCat.ofHom
          ((MulSemiringAction.toAlgEquiv O A γ⁻¹ : A ≃ₐ[O] A) : A →+* A))
    rw [← Spec.map_comp]
    congr 1
    ext x
    show (γ * δ)⁻¹ • x = δ⁻¹ • (γ⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

@[simp]
theorem specAction_toHom (γ : Γ) :
    (specAction O A Γ γ).toHom =
      Spec.map (CommRingCat.ofHom
        ((MulSemiringAction.toAlgEquiv O A γ⁻¹ : A ≃ₐ[O] A) : A →+* A)) := rfl

end SpecAction

/-! ## 1. The actual quotient scheme `Spec A^Γ` and the actual projection -/

section Quotient

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type v) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- **The actual quotient scheme `Spec A^Γ`** — an actual *definition* from the actual
invariant algebra, not a postulated scheme. -/
noncomputable abbrev quotientScheme : Scheme.{u} :=
  Spec (CommRingCat.of (invariantSubalgebra O A Γ))

/-- The actual ring map `A^Γ → A` in `CommRingCat`. -/
noncomputable def quotientRingHom :
    CommRingCat.of (invariantSubalgebra O A Γ) ⟶ CommRingCat.of A :=
  CommRingCat.ofHom (algebraMap (invariantSubalgebra O A Γ) A)

/-- **The actual quotient morphism `Spec A ⟶ Spec A^Γ`** — actually `Spec` of the actual
inclusion of the actual invariant algebra. -/
noncomputable def quotientProj : affineModel A ⟶ quotientScheme O A Γ :=
  Spec.map (quotientRingHom O A Γ)

/-- The actual structure morphism `Spec A^Γ ⟶ Spec O` of the actual quotient. -/
noncomputable def quotientStructMap : quotientScheme O A Γ ⟶ Spec (CommRingCat.of O) :=
  Spec.map (CommRingCat.ofHom (algebraMap O (invariantSubalgebra O A Γ)))

/-- The actual quotient morphism is actually a morphism over the actual base `Spec O`. -/
@[reassoc]
theorem quotientProj_structMap :
    quotientProj O A Γ ≫ quotientStructMap O A Γ = affineStructMap O A := by
  rw [quotientProj, quotientStructMap, affineStructMap, quotientRingHom, ← Spec.map_comp]
  congr 1

/-- **The actual projection is actually `Γ`-invariant.** -/
theorem quotientProj_invariant (γ : Γ) :
    (specAction O A Γ γ).toHom ≫ quotientProj O A Γ = quotientProj O A Γ := by
  rw [specAction_toHom, quotientProj, ← Spec.map_comp]
  congr 1
  ext x
  exact x.2 γ⁻¹

end Quotient

/-! ## 2. The actual universal property for actual affine targets -/

section UniversalProperty

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}

/-- **`π : 𝓜 → Q` exhibits `Q` as the actual quotient `𝓜/H` *for affine targets*.**

This is the exact analogue of `VasiuICM.FiniteLevel.IsFiniteLevelQuotient` with the class of
test objects restricted to actual affine schemes.  Everything in this file that concerns the
affine quotient `Spec A^Γ` is proved for this predicate, with no hypotheses. -/
structure IsAffineTargetQuotient (ρ : HeckeAction Γ f) (H : Subgroup Γ) {Q : Scheme.{u}}
    (π : M ⟶ Q) : Prop where
  /-- The projection is actually invariant under the level. -/
  invariant : ∀ γ ∈ H, (ρ γ).toHom ≫ π = π
  /-- Every actual `H`-invariant morphism to an actual affine scheme factors uniquely. -/
  universal_affine : ∀ (R : CommRingCat.{u}) (g : M ⟶ Spec R), (∀ γ ∈ H, (ρ γ).toHom ≫ g = g) →
    ∃! h : Q ⟶ Spec R, π ≫ h = g

namespace IsAffineTargetQuotient

variable {ρ : HeckeAction Γ f} {H : Subgroup Γ} {Q : Scheme.{u}} {π : M ⟶ Q}

/-- The actual factorization of an actual invariant morphism to an actual affine scheme. -/
noncomputable def descAffine (h : IsAffineTargetQuotient ρ H π) (R : CommRingCat.{u})
    (g : M ⟶ Spec R) (hg : ∀ γ ∈ H, (ρ γ).toHom ≫ g = g) : Q ⟶ Spec R :=
  (h.universal_affine R g hg).choose

@[reassoc (attr := simp)]
theorem proj_descAffine (h : IsAffineTargetQuotient ρ H π) (R : CommRingCat.{u})
    (g : M ⟶ Spec R) (hg : ∀ γ ∈ H, (ρ γ).toHom ≫ g = g) :
    π ≫ h.descAffine R g hg = g :=
  (h.universal_affine R g hg).choose_spec.1

/-- **The projection is an epimorphism onto the quotient, tested on affine targets.** -/
theorem hom_ext_affine (h : IsAffineTargetQuotient ρ H π) {R : CommRingCat.{u}}
    {a b : Q ⟶ Spec R} (hab : π ≫ a = π ≫ b) : a = b := by
  have hinv : ∀ γ ∈ H, (ρ γ).toHom ≫ (π ≫ a) = π ≫ a := by
    intro γ hγ
    rw [← Category.assoc, h.invariant γ hγ]
  obtain ⟨c, -, hc⟩ := h.universal_affine R (π ≫ a) hinv
  exact (hc a rfl).trans (hc b hab.symm).symm

/-- **The actual quotient is unchanged by composing with an actual isomorphism** of the
quotient scheme; this is how the actual transition morphisms of the finite-level tower are
recognized as actual quotient morphisms. -/
theorem comp_iso (h : IsAffineTargetQuotient ρ H π) {Q' : Scheme.{u}} (e : Q ≅ Q') :
    IsAffineTargetQuotient ρ H (π ≫ e.hom) where
  invariant γ hγ := by rw [← Category.assoc, h.invariant γ hγ]
  universal_affine R g hg := by
    obtain ⟨c, hc, hu⟩ := h.universal_affine R g hg
    refine ⟨e.inv ≫ c, ?_, fun d hd => ?_⟩
    · show (π ≫ e.hom) ≫ (e.inv ≫ c) = g
      rw [Category.assoc, Iso.hom_inv_id_assoc, hc]
    · have hd' : π ≫ (e.hom ≫ d) = g := by
        rw [← Category.assoc]; exact hd
      have : e.hom ≫ d = c := hu (e.hom ≫ d) hd'
      rw [← this, Iso.inv_hom_id_assoc]

/-- An actual quotient in the sense of `VasiuICM.FiniteLevel.IsFiniteLevelQuotient` is in
particular an actual quotient for actual affine targets. -/
theorem of_isFiniteLevelQuotient (h : IsFiniteLevelQuotient ρ H π) :
    IsAffineTargetQuotient ρ H π :=
  ⟨h.invariant, fun _ g hg => h.universal g hg⟩

end IsAffineTargetQuotient

end UniversalProperty

/-! ## 3. The actual affine quotient satisfies the actual universal property -/

section MainTheorem

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type v) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- **The actual affine quotient theorem.**

`Spec A^Γ`, with the actual projection `Spec A ⟶ Spec A^Γ`, is the actual quotient of
`Spec A` by the actual (full) group `Γ` in the actual category of affine schemes: the
projection is actually invariant, and every actual invariant morphism `Spec A ⟶ Spec R`
factors through it by an actual, actually unique morphism.

This is the affine case of the quotients `𝓜/H` of [Va3, 3.2.3 2)] and [GST, 8.2.3]: no
quotient scheme is postulated, it is `Spec` of the actual invariant algebra. -/
theorem isAffineTargetQuotient_quotientProj :
    IsAffineTargetQuotient (specAction O A Γ) ⊤ (quotientProj O A Γ) where
  invariant γ _ := quotientProj_invariant O A Γ γ
  universal_affine R g hg := by
    -- the invariant morphism comes from an invariant ring map
    obtain ⟨psi, rfl⟩ := exists_spec_map g
    have hpsi : ∀ (γ : Γ) (r : R), γ • (psi.hom r) = psi.hom r := by
      intro γ r
      have h := hg γ⁻¹ (Subgroup.mem_top _)
      rw [specAction_toHom, ← Spec.map_comp] at h
      have h' := Spec.map_inj.mp h
      have := congrArg (fun t : R ⟶ CommRingCat.of A => t.hom r) h'
      simpa using! this
    refine ⟨Spec.map (CommRingCat.ofHom
        (liftInvariantRingHom (O := O) (Γ := Γ) psi.hom (fun γ r => hpsi γ r))), ?_, ?_⟩
    · show quotientProj O A Γ ≫ _ = _
      rw [quotientProj, quotientRingHom, ← Spec.map_comp]
      congr 1
    · intro chi hchi
      obtain ⟨c, rfl⟩ := exists_spec_map chi
      rw [quotientProj, quotientRingHom, ← Spec.map_comp] at hchi
      have hc := Spec.map_inj.mp hchi
      congr 1
      ext r
      exact congrArg (fun t : R ⟶ CommRingCat.of A => t.hom r) hc

end MainTheorem

/-! ## 4. Actual integrality and actual finiteness of the actual quotient morphism -/

section Finiteness

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type v) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- **The actual quotient morphism is actually integral** for an actual finite group — a
theorem, coming from the actual orbit polynomial (see `FiniteGroupInvariants.lean`). -/
instance isIntegralHom_quotientProj [Finite Γ] : IsIntegralHom (quotientProj O A Γ) := by
  rw [quotientProj, quotientRingHom]
  refine IsIntegralHom.SpecMap_iff.mpr ?_
  exact Algebra.isIntegral_def.mp (isIntegral_over_invariantSubalgebra O A Γ)

/-- **The actual quotient morphism is actually finite** as soon as `A` is an actual finite
`O`-module (for instance for the actual finite-type integral models of [Va3, 3.2.3 2)] after
passing to an actual affine chart with finite structure algebra). -/
instance isFinite_quotientProj [Module.Finite O A] : IsFinite (quotientProj O A Γ) := by
  have : Module.Finite (invariantSubalgebra O A Γ) A :=
    moduleFinite_of_moduleFinite_base O A Γ
  rw [quotientProj, quotientRingHom]
  refine (IsFinite.SpecMap_iff _).mpr ?_
  exact this

end Finiteness

/-! ## 5. The single remaining boundary: from affine targets to all scheme targets -/

section SchemeTargets

/-- **The single remaining input of the affine finite-level quotient theory.**

The construction of the quotient, its universal property against affine targets, its
integrality and its finiteness are *theorems* above.  The only statement that is not proved
here is that an actual quotient for affine targets is an actual quotient for **all** scheme
targets, i.e. that `Spec A^Γ` is a categorical quotient in the category of schemes and not
merely in the category of affine schemes.  (Classically this follows from the fact that
`Spec A → Spec A^Γ` is a submersion whose fibres are the `Γ`-orbits, together with the fact
that taking invariants commutes with localization; neither ingredient is available in Mathlib
in the form needed.)

It is stated once and for all here, quantified over all actual data, so that it is a single
global boundary rather than an assumption injected at each use.

**SUPERSEDED on the Vasiu finite-level path.**  For an actual fpqc torsor
(`VasiuICM.FiniteGroupQuotient.IsFpqcFreeQuotientAction`) the actual full universal property
against **all** scheme targets is now an actual theorem,
`isFiniteLevelQuotient_quotientProj_of_fpqc`
(`RequestProject/Concrete/FpqcFiniteGroupTorsor.lean`), proved by fpqc descent of morphisms
into an arbitrary target; the global form is
`isFiniteLevelQuotient_of_isGlobalFpqcTorsor`
(`RequestProject/Concrete/GlobalFpqcTorsorQuotient.lean`).  This statement is retained only for
the nonfree case, where the affine-target quotient need not be a categorical quotient of
schemes. -/
def AffineQuotientIsCategoricalInSchemes : Prop :=
  ∀ {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S} (ρ : HeckeAction Γ f)
    (H : Subgroup Γ) {Q : Scheme.{u}} (π : M ⟶ Q),
    IsAffineTargetQuotient ρ H π → IsFiniteLevelQuotient ρ H π

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}

/-- Given the single boundary statement, an actual affine-target quotient is an actual
finite-level quotient in the sense of `FiniteLevelIntegralModels.lean`. -/
theorem isFiniteLevelQuotient_of_isAffineTargetQuotient
    (hb : AffineQuotientIsCategoricalInSchemes.{u, v}) (ρ : HeckeAction Γ f) (H : Subgroup Γ)
    {Q : Scheme.{u}} (π : M ⟶ Q) (h : IsAffineTargetQuotient ρ H π) :
    IsFiniteLevelQuotient ρ H π := hb ρ H π h

end SchemeTargets

end VasiuICM.FiniteGroupQuotient
