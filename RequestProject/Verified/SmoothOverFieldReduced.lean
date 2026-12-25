import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-!
# A smooth algebra over a field is reduced, and a smooth scheme over a field is reduced

Informal source references.

* Round M-CRYS 6R of this project: the field-base cleanup of the Mazur–Messing
  universal-extension development (B. Mazur and W. Messing, *Universal extensions
  and one dimensional crystalline cohomology*, LNM 370, Ch. I; W. Messing, *The
  crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I).  There the
  statement `Γ(A, O_A) = K` for an abelian variety `A/K` was available only under
  the extra hypothesis `IsIntegral A.carrier`.  Smoothness of the structure
  morphism is exactly what removes it, through reducedness of the total space.
* Stacks project, tags 00TQ / 00TV / 02G1: a smooth algebra over a field is
  geometrically regular, in particular reduced.  The proof formalized here is the
  elementary one that avoids all dimension theory and regular local rings (which
  the pinned Mathlib does not have): a standard smooth algebra is *étale over the
  polynomial ring in its non-relation variables*, and an algebra that is étale
  over a domain embeds, by flatness, in its generic fibre, which is étale over a
  field, hence a finite product of finite separable field extensions.

## Main declarations

* `VasiuICM.SmoothReduced.isReduced_of_isStandardSmooth` — a standard smooth
  algebra over a field is reduced.
* `VasiuICM.SmoothReduced.isReduced_of_smooth` — a smooth algebra over a field is
  reduced (smoothness is standard smooth locally on the source).
* `VasiuICM.SmoothReduced.isReduced_of_smooth_over_field` — a scheme smooth over
  `Spec K` is reduced.

No proof holes or new axioms.
-/

universe u

open Algebra MvPolynomial

namespace VasiuICM
namespace SmoothReduced

/-! ## 1. Splitting a submersive presentation over the non-relation variables -/

section Split

variable {K S : Type u} [Field K] [CommRing S] [Algebra K S] {σ τ : Type}

/-- **Compatibility of partial derivatives with the splitting isomorphism**
`K[σ ⊕ τ] ≃ (K[τ])[σ]`: differentiating with respect to a variable of `σ` is the
same operation on both sides. -/
lemma sumAlgEquiv_pderiv (i : σ) (p : MvPolynomial (σ ⊕ τ) K) :
    sumAlgEquiv K σ τ (pderiv (Sum.inl i) p) = pderiv i (sumAlgEquiv K σ τ p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [sumToIter_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p n hp =>
      rw [pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, pderiv_mul]
      rcases n with s | t
      · simp [sumToIter_Xl, pderiv_X, Pi.single_apply]
      · simp [sumToIter_Xr, pderiv_X]

variable [Algebra (MvPolynomial τ K) S] [IsScalarTower K (MvPolynomial τ K) S]

/-- **Evaluation is compatible with the splitting isomorphism.**  If the
`K[τ]`-algebra structure on `S` is the one induced by the `τ`-variables, then
evaluating a polynomial in `K[σ ⊕ τ]` is the same as evaluating its image in
`(K[τ])[σ]` at the `σ`-variables. -/
lemma aeval_sumAlgEquiv (val : (σ ⊕ τ) → S)
    (halg : ∀ p : MvPolynomial τ K,
      algebraMap (MvPolynomial τ K) S p = aeval val (rename Sum.inr p))
    (p : MvPolynomial (σ ⊕ τ) K) :
    aeval (R := MvPolynomial τ K) (fun s : σ => val (Sum.inl s)) (sumAlgEquiv K σ τ p)
      = aeval val p := by
  have h : ((aeval (R := MvPolynomial τ K) (fun s : σ => val (Sum.inl s))).restrictScalars K).comp
      (sumAlgEquiv K σ τ).toAlgHom = (aeval val : MvPolynomial (σ ⊕ τ) K →ₐ[K] S) := by
    apply MvPolynomial.algHom_ext
    rintro (s | t)
    · simp
    · simp [sumToIter_Xr, halg]
  exact DFunLike.congr_fun h p

/-- The family of generators of `S` over `K[τ]` obtained from a family of
generators over `K` indexed by `σ ⊕ τ`, by regarding the `τ`-variables as
scalars. -/
noncomputable def splitGens (P : Algebra.Generators K S (σ ⊕ τ))
    (key : ∀ p, aeval (R := MvPolynomial τ K) (fun s : σ => P.val (Sum.inl s))
        (sumAlgEquiv K σ τ p) = aeval P.val p) :
    Algebra.Generators (MvPolynomial τ K) S σ where
  val := fun s => P.val (Sum.inl s)
  σ' := fun s => sumAlgEquiv K σ τ (P.σ s)
  aeval_val_σ' := by intro s; rw [key]; simp

omit [IsScalarTower K (MvPolynomial τ K) S] in
@[simp] lemma splitGens_val (P : Algebra.Generators K S (σ ⊕ τ)) (key) (s : σ) :
    (splitGens P key).val s = P.val (Sum.inl s) := rfl

omit [IsScalarTower K (MvPolynomial τ K) S] in
/-- The kernel of the split family of generators is the image of the original
kernel under the splitting isomorphism. -/
lemma splitGens_ker (P : Algebra.Generators K S (σ ⊕ τ))
    (key : ∀ p, aeval (R := MvPolynomial τ K) (fun s : σ => P.val (Sum.inl s))
        (sumAlgEquiv K σ τ p) = aeval P.val p) :
    (splitGens P key).ker
      = Ideal.map (sumAlgEquiv K σ τ).toAlgHom.toRingHom P.ker := by
  have hsurj : Function.Surjective (sumAlgEquiv K σ τ).toAlgHom.toRingHom :=
    (sumAlgEquiv K σ τ).surjective
  have hcomap : Ideal.comap (sumAlgEquiv K σ τ).toAlgHom.toRingHom (splitGens P key).ker
      = P.ker := by
    ext p
    rw [Ideal.mem_comap, Algebra.Generators.ker_eq_ker_aeval_val,
      Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker, RingHom.mem_ker]
    show aeval (R := MvPolynomial τ K) (fun s : σ => P.val (Sum.inl s))
      (sumAlgEquiv K σ τ p) = 0 ↔ _
    rw [key]
    rfl
  rw [← hcomap, Ideal.map_comap_of_surjective _ hsurj]

/-- The presentation of `S` over `K[τ]` obtained by splitting off the
`τ`-variables. -/
noncomputable def splitPres (P : Algebra.Presentation K S (σ ⊕ τ) σ)
    (key : ∀ p, aeval (R := MvPolynomial τ K) (fun s : σ => P.val (Sum.inl s))
        (sumAlgEquiv K σ τ p) = aeval P.val p) :
    Algebra.Presentation (MvPolynomial τ K) S σ σ where
  __ := splitGens P.toGenerators key
  relation := fun j => sumAlgEquiv K σ τ (P.relation j)
  span_range_relation_eq_ker := by
    rw [splitGens_ker P.toGenerators key, ← P.span_range_relation_eq_ker, Ideal.map_span]
    congr 1
    ext x
    simp

omit [IsScalarTower K (MvPolynomial τ K) S] in
@[simp] lemma splitPres_relation (P : Algebra.Presentation K S (σ ⊕ τ) σ) (key) (j : σ) :
    (splitPres P key).relation j = sumAlgEquiv K σ τ (P.relation j) := rfl

omit [IsScalarTower K (MvPolynomial τ K) S] in
@[simp] lemma splitPres_val (P : Algebra.Presentation K S (σ ⊕ τ) σ) (key) (s : σ) :
    (splitPres P key).val s = P.val (Sum.inl s) := rfl

/-- The pre-submersive presentation of `S` over `K[τ]` obtained by splitting off
the `τ`-variables: the relations are indexed by `σ` and are mapped to the
`σ`-variables by the identity. -/
noncomputable def splitPreSub [Finite σ] (P : PreSubmersivePresentation K S (σ ⊕ τ) σ)
    (key : ∀ p, aeval (R := MvPolynomial τ K) (fun s : σ => P.val (Sum.inl s))
        (sumAlgEquiv K σ τ p) = aeval P.val p) :
    PreSubmersivePresentation (MvPolynomial τ K) S σ σ where
  __ := splitPres P.toPresentation key
  map := _root_.id
  map_inj := fun _ _ h => h

omit [IsScalarTower K (MvPolynomial τ K) S] in
@[simp] lemma splitPreSub_map [Finite σ] (P : PreSubmersivePresentation K S (σ ⊕ τ) σ) (key) :
    (splitPreSub P key).map = _root_.id := rfl

omit [IsScalarTower K (MvPolynomial τ K) S] in
/-- **The splitting does not change the Jacobian.** -/
lemma splitPreSub_jacobian [Finite σ] (P : PreSubmersivePresentation K S (σ ⊕ τ) σ)
    (hmap : P.map = Sum.inl)
    (key : ∀ p, aeval (R := MvPolynomial τ K) (fun s : σ => P.val (Sum.inl s))
        (sumAlgEquiv K σ τ p) = aeval P.val p) :
    (splitPreSub P key).jacobian = P.jacobian := by
  classical
  cases nonempty_fintype σ
  have hmat : (splitPreSub P key).jacobiMatrix
      = P.jacobiMatrix.map (sumAlgEquiv K σ τ).toAlgHom.toRingHom := by
    refine Matrix.ext fun i j => ?_
    rw [PreSubmersivePresentation.jacobiMatrix_apply, Matrix.map_apply,
      PreSubmersivePresentation.jacobiMatrix_apply]
    simp only [splitPreSub_map, id_eq, hmap]
    exact (sumAlgEquiv_pderiv i (P.relation j)).symm
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, hmat, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det]
  rw [Algebra.Generators.algebraMap_apply, Algebra.Generators.algebraMap_apply]
  exact key _

/-- The submersive presentation of `S` over `K[τ]`. -/
noncomputable def splitSub [Finite σ] (P : SubmersivePresentation K S (σ ⊕ τ) σ)
    (hmap : P.map = Sum.inl)
    (key : ∀ p, aeval (R := MvPolynomial τ K) (fun s : σ => P.val (Sum.inl s))
        (sumAlgEquiv K σ τ p) = aeval P.val p) :
    SubmersivePresentation (MvPolynomial τ K) S σ σ where
  __ := splitPreSub P.toPreSubmersivePresentation key
  jacobian_isUnit := by
    rw [splitPreSub_jacobian _ hmap]
    exact P.jacobian_isUnit

omit [IsScalarTower K (MvPolynomial τ K) S] in
/-- **A split submersive presentation makes `S` étale over the polynomial ring in
the non-relation variables.** -/
lemma isStandardSmoothOfRelativeDimension_zero_split [Finite σ] [Finite τ]
    (P : SubmersivePresentation K S (σ ⊕ τ) σ) (hmap : P.map = Sum.inl)
    (key : ∀ p, aeval (R := MvPolynomial τ K) (fun s : σ => P.val (Sum.inl s))
        (sumAlgEquiv K σ τ p) = aeval P.val p) :
    Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial τ K) S :=
  (splitSub P hmap key).isStandardSmoothOfRelativeDimension (by
    simp [Algebra.Presentation.dimension])

end Split

/-! ## 2. Étale over a domain implies reduced -/

/-- **An algebra étale over an integral domain is reduced.**

By flatness `S` embeds into `Frac(R) ⊗[R] S`, which is étale over the field
`Frac(R)`, hence a finite product of finite separable field extensions, hence
reduced. -/
theorem isReduced_of_etale_of_isDomain (R S : Type u) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] : IsReduced S := by
  classical
  let F := FractionRing R
  haveI : Algebra.Etale F (TensorProduct R F S) := inferInstance
  haveI : IsReduced (TensorProduct R F S) := by
    obtain ⟨I, _, Ai, _, _, e, h⟩ := (Algebra.Etale.iff_exists_algEquiv_prod F
      (TensorProduct R F S)).1 inferInstance
    exact isReduced_of_injective e.toRingHom e.injective
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : S →ₐ[R] TensorProduct R F S)
    (Algebra.TensorProduct.includeRight_injective
      (IsFractionRing.injective R F))

/-! ## 3. Standard smooth over a field implies reduced -/

/-- **A standard smooth algebra over a field is reduced.**

After reindexing, the submersive presentation has variables `σ ⊕ τ` with the
relations indexed by `σ` mapped to the `σ`-variables; then `S` is étale over
`K[τ]`, a polynomial ring over a field, hence a domain, and
`isReduced_of_etale_of_isDomain` applies. -/
theorem isReduced_of_isStandardSmooth (K S : Type u) [Field K] [CommRing S] [Algebra K S]
    [Algebra.IsStandardSmooth K S] : IsReduced S := by
  classical
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth K S›.out
  set τ : Type := ↥(Set.range P.map)ᶜ with hτ
  haveI : Finite τ := Subtype.finite
  let eσ : σ ≃ ↥(Set.range P.map) := Equiv.ofInjective P.map P.map_inj
  let e : σ ⊕ τ ≃ ι := (eσ.sumCongr (Equiv.refl τ)).trans (Equiv.Set.sumCompl (Set.range P.map))
  have he : ∀ s : σ, e (Sum.inl s) = P.map s := by
    intro s
    show (Equiv.Set.sumCompl (Set.range P.map)) (Sum.inl (eσ s)) = P.map s
    rw [Equiv.Set.sumCompl_apply_inl]
    rfl
  let P' : SubmersivePresentation K S (σ ⊕ τ) σ := P.reindex e (Equiv.refl σ)
  have hmap : P'.map = Sum.inl := by
    funext s
    have : P'.map s = e.symm (P.map s) := rfl
    rw [this, ← he s, Equiv.symm_apply_apply]
  letI : Algebra (MvPolynomial τ K) S :=
    (((aeval P'.val).comp (rename Sum.inr) : MvPolynomial τ K →ₐ[K] S)).toRingHom.toAlgebra
  have halg : ∀ p : MvPolynomial τ K,
      algebraMap (MvPolynomial τ K) S p = aeval P'.val (rename Sum.inr p) := fun _ => rfl
  haveI : IsScalarTower K (MvPolynomial τ K) S := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    rw [halg]
    simp
  have key := aeval_sumAlgEquiv (K := K) (S := S) (σ := σ) (τ := τ) P'.val halg
  haveI := isStandardSmoothOfRelativeDimension_zero_split P' hmap key
  haveI : Algebra.Etale (MvPolynomial τ K) S := inferInstance
  exact isReduced_of_etale_of_isDomain (MvPolynomial τ K) S

/-! ## 4. Smooth over a field implies reduced -/

/-- **A smooth algebra over a field is reduced.**

Smoothness is standard smoothness locally on the source
(`Algebra.Smooth.exists_span_eq_top_isStandardSmooth`), reducedness can be
checked on localizations at maximal ideals, and each such localization is a
localization of a standard smooth algebra. -/
theorem isReduced_of_smooth (K S : Type u) [Field K] [CommRing S] [Algebra K S]
    [Algebra.Smooth K S] : IsReduced S := by
  classical
  obtain ⟨s, hs, h⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth K S
  constructor
  intro a ha
  -- every element of the spanning family kills `a` after raising to some power
  have key : ∀ t ∈ s, ∃ k : ℕ, t ^ k * a = 0 := by
    intro t ht
    haveI := h t ht
    haveI : IsReduced (Localization.Away t) :=
      isReduced_of_isStandardSmooth K (Localization.Away t)
    have h0 : algebraMap S (Localization.Away t) a = 0 := (ha.map _).eq_zero
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers t)] at h0
    obtain ⟨⟨m, k, rfl⟩, hm⟩ := h0
    exact ⟨k, hm⟩
  obtain ⟨t', ht's, ht'⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  have key' : ∀ t : S, ∃ k : ℕ, t ∈ s → t ^ k * a = 0 := by
    intro t
    by_cases ht : t ∈ s
    · obtain ⟨k, hk⟩ := key t ht
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose k hk using key'
  set n : ℕ := t'.sup k with hn
  have hkill : ∀ t ∈ (t' : Finset S), t ^ n * a = 0 := by
    intro t ht
    have hle : k t ≤ n := Finset.le_sup ht
    have hpow : t ^ n = t ^ k t * t ^ (n - k t) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, mul_comm (t ^ k t), mul_assoc, hk t (ht's ht), mul_zero]
  have hspan : Ideal.span ((fun x => x ^ n) '' (t' : Set S)) = ⊤ :=
    Ideal.span_pow_eq_top _ ht' n
  have hmem : (1 : S) ∈ Ideal.span ((fun x => x ^ n) '' (t' : Set S)) := by
    rw [hspan]; trivial
  have hle : Ideal.span ((fun x => x ^ n) '' (t' : Set S))
      ≤ (Submodule.span S {a}).annihilator := by
    rw [Ideal.span_le]
    rintro _ ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_annihilator_span_singleton]
    simpa using! hkill t ht
  have := hle hmem
  rw [Submodule.mem_annihilator_span_singleton] at this
  simpa using! this

/-! ## 5. The scheme-theoretic statement -/

open AlgebraicGeometry CategoryTheory

/-- **A scheme smooth over a field is reduced.** -/
theorem isReduced_of_smooth_over_field {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [Smooth f] : IsReduced X := by
  haveI : ∀ i, IsReduced (X.affineCover.X i) := by
    intro i
    have hsm : Smooth (X.affineCover.f i ≫ f) := inferInstance
    have hring : RingHom.Smooth ((X.affineCover.f i ≫ f).appTop).hom :=
      (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp hsm
    have hiso : RingHom.Smooth
        (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (X.affineCover.f i ≫ f).appTop).hom) := by
      exact (RingHom.Smooth.propertyIsLocal.respectsIso).2 _
        (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv hring
    letI : Algebra K Γ(X.affineCover.X i, ⊤) :=
      (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (X.affineCover.f i ≫ f).appTop).hom).toAlgebra
    haveI : Algebra.Smooth K Γ(X.affineCover.X i, ⊤) := hiso
    haveI : IsReduced Γ(X.affineCover.X i, ⊤) := isReduced_of_smooth K _
    exact isReduced_of_isAffine_isReduced _
  exact IsReduced.of_openCover _ X.affineCover

end SmoothReduced
end VasiuICM
