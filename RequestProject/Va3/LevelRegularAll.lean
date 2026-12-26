import RequestProject.Va3.IsGoodFullPrimeToP
import RequestProject.Va3.InvariantQuotientScheme
import RequestProject.Va3.FiniteOrbits
import RequestProject.Va3.SectionContinuity
import RequestProject.Va3.GeometricQuotientDescent

/-!
# Regularity of every level of a full model with finite transitions (OPEN-7)

For the full model `C` of Va3 3.2.3 whose transitions `M/H → M/H'` are finite for all compact open
`H ≤ H'` (Va3 3.2.3 2): `M/H'` is the quotient of `M/H` by the finite group `H'/H`), every level
`M/K`, also above `H₀`, is regular in the sense of `LevelRegular`. The proof:

* sections of `M` over the preimage of an affine open of `M/K` have open stabilisers in `K`
  (`M = lim M/H`, affine transitions), so finite orbits;
* `M/K` is a categorical quotient, so its affine sections are exactly the `K`-invariant sections
  of `M` (`exists_app_of_isQuotient`, `app_injective_of_isQuotient`);
* `π`-normality: compare with the smooth level `K ∩ H₀` through the ring lemma `closed_of_factor`;
* reducedness and surjectivity: the transition `M/(K ∩ H₀) → M/K` is injective on affine sections,
  hence scheme-theoretically dominant, and finite, hence surjective.
-/

noncomputable section

namespace VasiuICM.IntegralBirational

/-- **`π`-normality through a factorization.** Let `A → R → B` with `A → B` injective, `R`
`π`-normal, and suppose that whenever `π^n r` lies in `A`, the image of `r` in `B` comes from `A`.
Then `A` is integrally closed in `A[1/π]`. -/
theorem closed_of_factor {A R B : Type*} [CommRing A] [CommRing R] [CommRing B]
    (f : A →+* R) (g : R →+* B) (πA : A) (hinj : Function.Injective (g.comp f))
    (hRtors : ∀ (n : ℕ) (r : R), f πA ^ n * r = 0 → r = 0)
    (hRcl : ∀ x : Localization.Away (f πA), IsIntegral R x → ∃ r : R, algebraMap R _ r = x)
    (hdesc : ∀ (n : ℕ) (r : R) (a : A), f πA ^ n * r = f a → ∃ c : A, g (f c) = g r) :
    ∀ x : Localization.Away πA, IsIntegral A x → ∃ a : A, algebraMap A _ a = x := by
  intro x hx
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers πA) x
  change IsIntegral A (IsLocalization.mk' (Localization.Away πA) a
    (⟨πA ^ n, n, rfl⟩ : Submonoid.powers πA)) at hx
  change ∃ c, algebraMap A _ c = IsLocalization.mk' (Localization.Away πA) a
    (⟨πA ^ n, n, rfl⟩ : Submonoid.powers πA)
  let φ : Localization.Away πA →+* Localization.Away (f πA) :=
    IsLocalization.Away.map (Localization.Away πA) (Localization.Away (f πA)) f πA
  have hcomp : (algebraMap R (Localization.Away (f πA))).comp f =
      φ.comp (algebraMap A (Localization.Away πA)) := by
    ext y
    simp [φ, IsLocalization.Away.map]
  have hint := IsIntegral.map_of_comp_eq f φ hcomp hx
  obtain ⟨r, hr⟩ := hRcl _ hint
  have hφ : φ (IsLocalization.mk' (Localization.Away πA) a
        (⟨πA ^ n, n, rfl⟩ : Submonoid.powers πA)) =
      IsLocalization.mk' (Localization.Away (f πA)) (f a)
        (⟨f πA ^ n, n, rfl⟩ : Submonoid.powers (f πA)) := by
    simp only [φ, IsLocalization.Away.map, IsLocalization.map_mk']
    congr 1; ext; simp
  rw [hφ] at hr
  have h1 := (IsLocalization.mk'_eq_iff_eq_mul.1 hr.symm)
  rw [← map_mul] at h1
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (f πA)) _).1 h1
  have h2 : f πA ^ m * (f πA ^ n * r - f a) = 0 := by
    simp only at hm; rw [mul_sub, hm]; ring
  have h3 : f πA ^ n * r = f a := sub_eq_zero.1 (hRtors m _ h2)
  obtain ⟨c, hc⟩ := hdesc n r a h3
  have h4 : πA ^ n * c = a := hinj (by
    simp only [RingHom.comp_apply, map_mul, map_pow, hc]
    rw [← map_pow, ← map_mul, h3])
  refine ⟨c, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← h4, map_mul, mul_comm]

end VasiuICM.IntegralBirational

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
  VasiuICM.InvarianceTransfer

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)
  (hfin : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
    IsFinite (C.levels.transition h))

/-- The action of a level on `M`. -/
def σL (K : CompactOpenSubgroup Γ) (k : K.toSubgroup) : C.model ⟶ C.model := (C.action k.1).toHom

theorem σL_one (K : CompactOpenSubgroup Γ) : σL C K 1 = 𝟙 _ := by simp [σL]

theorem σL_mul (K : CompactOpenSubgroup Γ) (a b : K.toSubgroup) :
    σL C K (a * b) = σL C K b ≫ σL C K a := by simp [σL]

theorem proj_invariant (K : CompactOpenSubgroup Γ) (k : K.toSubgroup) :
    σL C K k ≫ (C.levels K).proj = (C.levels K).proj :=
  (C.levels K).isQuotient.invariant k.1 k.2

/-- **Open stabilisers** of sections of `M` over preimages of affine opens of any level, when the
transitions are affine. -/
theorem proj_isOpen_stab
    (hA : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsAffineHom (C.levels.transition h)) (K : CompactOpenSubgroup Γ) (W : (C.levels K).Q.Opens)
    (hW : IsAffineOpen W) (b : Γ(C.model, (C.levels K).proj ⁻¹ᵁ W)) :
    IsOpen {k : K.toSubgroup | secMap (σL C K)
      (C.levels K).proj (proj_invariant C K) k W b = b} := by
  haveI : ∀ {i j : LevelsBelow K} (h : i ⟶ j),
      IsAffineHom ((belowLevelDiagram C.levels K).map h) := fun {i j} h => by
    exact hA (H := i.1) (H' := j.1) (leOfHom h)
  let B : C.model.Opens := (C.levels K).proj ⁻¹ᵁ W
  obtain ⟨j, hji, hfix⟩ := exists_level_fixing_section (D := C.levels) (H₀ := K)
    C.isLimitOfLevels ⟨K, le_rfl⟩ W hW (B.topIso.inv b)
  have hfixB : ∀ k (hk : k ∈ j.1.toSubgroup) (e : B ≤ (C.action k).toHom ⁻¹ᵁ B),
      (C.action k).toHom.appLE B B e b = b := by
    intro k hk e
    have h1 := hfix k hk
    dsimp only [Scheme.Hom.appTop] at h1
    rw [Scheme.Hom.resLE_app_top] at h1
    simp only [CommRingCat.comp_apply] at h1
    rw [← CommRingCat.comp_apply B.topIso.inv B.topIso.hom, Iso.inv_hom_id,
      CommRingCat.id_apply] at h1
    exact (ConcreteCategory.bijective_of_isIso B.topIso.inv).1 h1
  let N : Subgroup K.toSubgroup := j.1.toSubgroup.subgroupOf K.toSubgroup
  have hN : IsOpen (N : Set K.toSubgroup) := j.1.isOpen.preimage continuous_subtype_val
  have hNS : N ≤ SectionContinuity.stab (σL C K)
      (C.levels K).proj (proj_invariant C K) (σL_one C K)
      (σL_mul C K) W b := fun k hk => hfixB k.1 hk _
  exact Subgroup.isOpen_mono hNS hN

theorem proj_finite_orbits
    (hA : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsAffineHom (C.levels.transition h)) (K : CompactOpenSubgroup Γ) (W : (C.levels K).Q.Opens)
    (hW : IsAffineOpen W) (b : Γ(C.model, (C.levels K).proj ⁻¹ᵁ W)) :
    (Set.range fun k => secMap (σL C K)
      (C.levels K).proj (proj_invariant C K) k W b).Finite := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 K.isCompact'
  exact FiberOrbit.finite_range_secMap _ _ (proj_invariant C K)
    (σL_one C K) (σL_mul C K) W b
    (proj_isOpen_stab C hA K W hW b)

include hfin in
/-- **Every level of a full model with finite transitions is regular** (OPEN-7). For a compact
open `K`, also one not contained in `H₀`, the level `M/K` is reduced, `π`-normal on affine opens
for every regular `π` of `O`, has finite transitions below it and a surjective projection. -/
theorem levelRegular_of_finite (K : CompactOpenSubgroup Γ) : LevelRegular C K := by
  haveI : IsAffine (baseScheme O) := inferInstanceAs (IsAffine (Spec (CommRingCat.of O)))
  haveI : Flat C.structureMorphism := C.core.flat
  haveI : IsIntegralHom (C.levels K).proj :=
    isIntegralHom_proj_of_finite C.isLimitOfLevels hfin K
  let K' := K.inf C.baseLevel
  have hK'K : K'.toSubgroup ≤ K.toSubgroup := inf_le_left
  have hK'0 : K'.toSubgroup ≤ C.baseLevel.toSubgroup := inf_le_right
  have hreg' := levelRegular_of_le C hK'0
  haveI : IsReduced (C.levels K').Q := hreg'.reduced
  let t := C.levels.transition hK'K
  haveI : IsFinite t := hfin hK'K
  let p' := (C.levels K').proj
  let p := (C.levels K).proj
  have hpt : p' ≫ t = p := C.levels.proj_transition hK'K
  have hcat : ∀ {T' : Scheme.{0}} (g : C.model ⟶ T'), (∀ i, σL C K i ≫ g = g) →
      ∃! h : (C.levels K).Q ⟶ T', p ≫ h = g := fun g hg =>
    (C.levels K).isQuotient.universal g (fun γ hγ => hg ⟨γ, hγ⟩)
  have horb := fun U hU b => proj_finite_orbits C (fun _ _ h => have := hfin h; inferInstance)
    K U hU b
  have hinjp : ∀ W, IsAffineOpen W → Function.Injective (p.app W) := fun W hW =>
    InvariantQuotientScheme.app_injective_of_isQuotient p (σL C K) (proj_invariant C K) horb
      hcat W hW
  have hle : ∀ W : (C.levels K).Q.Opens, p ⁻¹ᵁ W ≤ p' ⁻¹ᵁ (t ⁻¹ᵁ W) := fun W => by
    rw [← Scheme.Hom.comp_preimage, hpt]
  have hcomp : ∀ W : (C.levels K).Q.Opens,
      t.app W ≫ p'.appLE (t ⁻¹ᵁ W) (p ⁻¹ᵁ W) (hle W) = p.app W := fun W => by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.app_eq_appLE]
    exact GeometricQuotient.appLE_congr' hpt _ _ _ _
  have hinjt : ∀ W, IsAffineOpen W → Function.Injective (t.app W) := fun W hW x y hxy => by
    apply hinjp W hW
    rw [← hcomp W, CommRingCat.comp_apply, CommRingCat.comp_apply, hxy]
  -- `t` is scheme-theoretically dominant
  haveI : IsSchemeTheoreticallyDominant t := by
    refine ⟨Scheme.IdealSheafData.ext (funext fun U => ?_)⟩
    rw [t.ker_apply U, Scheme.IdealSheafData.ideal_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (hinjt U U.2)
  refine ⟨IsSchemeTheoreticallyDominant.isReduced t, fun π hπ W hW => ?_,
    fun _ _ h _ => hfin h, ?_⟩
  · -- `π`-normality
    let πA := (C.levels K).structMor.appLE ⊤ W le_top π
    have hW' : IsAffineOpen (t ⁻¹ᵁ W) := IsAffineHom.isAffine_preimage W hW
    have hpW : IsAffineOpen (p ⁻¹ᵁ W) := IsAffineHom.isAffine_preimage W hW
    have hfπ : t.app W πA = (C.levels K').structMor.appLE ⊤ (t ⁻¹ᵁ W) le_top π := by
      rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply]
      exact congrArg (fun φ : Γ(baseScheme O, ⊤) ⟶ _ => φ π)
        ((Scheme.Hom.appLE_comp_appLE t (C.levels K).structMor ⊤ W (t ⁻¹ᵁ W) le_top le_rfl).trans
          (GeometricQuotient.appLE_congr' (C.levels.transition_structMor hK'K) _ _ _ _))
    have hgπ : p.app W πA = C.structureMorphism.appLE ⊤ (p ⁻¹ᵁ W) le_top π := by
      rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply]
      exact congrArg (fun φ : Γ(baseScheme O, ⊤) ⟶ _ => φ π)
        ((Scheme.Hom.appLE_comp_appLE p (C.levels K).structMor ⊤ W (p ⁻¹ᵁ W) le_top le_rfl).trans
          (GeometricQuotient.appLE_congr' (C.levels K).proj_structMor _ _ _ _))
    have hMtors : ∀ (n : ℕ) (b : Γ(C.model, p ⁻¹ᵁ W)), p.app W πA ^ n * b = 0 → b = 0 :=
      fun n b h => FlatTorsion.eq_zero_of_pow_mul C.structureMorphism π hπ _ hpW n b
        (by rw [← hgπ]; exact h)
    have htorsA : ∀ (n : ℕ) (a : Γ((C.levels K).Q, W)), πA ^ n * a = 0 → a = 0 := fun n a h => by
      apply hinjp W hW
      rw [map_zero]
      apply hMtors n
      rw [← map_pow, ← map_mul, h, map_zero]
    refine ⟨htorsA, ?_⟩
    obtain ⟨hRtors, hRcl⟩ := hreg'.piNormal π hπ (t ⁻¹ᵁ W) hW'
    rw [← hfπ] at hRtors hRcl
    refine VasiuICM.IntegralBirational.closed_of_factor (t.app W).hom
      (p'.appLE (t ⁻¹ᵁ W) (p ⁻¹ᵁ W) (hle W)).hom πA ?_ hRtors hRcl ?_
    · intro x y hxy
      apply hinjp W hW
      rw [← hcomp W]; exact hxy
    · intro n r a h
      set b := p'.appLE (t ⁻¹ᵁ W) (p ⁻¹ᵁ W) (hle W) r
      have hgf : ∀ y, p'.appLE (t ⁻¹ᵁ W) (p ⁻¹ᵁ W) (hle W) (t.app W y) = p.app W y := fun y => by
        rw [← CommRingCat.comp_apply, hcomp W]
      have hb : p.app W πA ^ n * b = p.app W a := by
        have := congrArg (p'.appLE (t ⁻¹ᵁ W) (p ⁻¹ᵁ W) (hle W)) h
        rw [map_mul, map_pow, hgf, hgf] at this
        exact this
      have hinv : ∀ k, secMap (σL C K) p (proj_invariant C K) k W b = b := fun k => by
        have h1 := congrArg (secMap (σL C K) p (proj_invariant C K) k W) hb
        rw [map_mul, map_pow, InvariantQuotientScheme.secMap_app_base,
          InvariantQuotientScheme.secMap_app_base, ← hb] at h1
        have h2 : p.app W πA ^ n * (secMap (σL C K) p (proj_invariant C K) k W b - b) = 0 := by
          rw [mul_sub, h1, sub_self]
        exact sub_eq_zero.1 (hMtors n _ h2)
      obtain ⟨c, hc⟩ := InvariantQuotientScheme.exists_app_of_isQuotient p (σL C K)
        (proj_invariant C K) horb hcat W hW b hinv
      exact ⟨c, by
        change p'.appLE (t ⁻¹ᵁ W) (p ⁻¹ᵁ W) (hle W) (t.app W c) = b
        rw [hgf, hc]⟩
  · -- surjectivity
    have hrange : Set.range t = Set.univ := by
      rw [← t.isClosedMap.isClosed_range.closure_eq]
      exact t.denseRange.closure_eq
    intro y
    obtain ⟨x, rfl⟩ := Set.range_eq_univ.1 hrange y
    obtain ⟨z, rfl⟩ := hreg'.surj x
    exact ⟨z, by show p z = t (p' z); rw [← Scheme.Hom.comp_apply, hpt]⟩

variable {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  [TotallyDisconnectedSpace Γ₁]

include hfin in
/-- **Goodness from the generic-fibre data alone**, when the transitions of `C` are finite: no
regularity input on the levels. -/
theorem hgood_of_shimura_finite (ϕ : Γ₁ →* Γ) (hϕ : Continuous ϕ) (U : C.model.Opens)
    (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (π : Γ(baseScheme O, ⊤)) (hπ : IsRegular π)
    (hdata : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
      K₁.toSubgroup.map ϕ ≤ K₂.toSubgroup ∧ Nonempty (ShimuraGenericData C ϕ U hUc hU K₁ K₂ π)) :
    ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
      FiniteLevel.InducedQuotient.IsGood C.action ϕ U hU K₁.toSubgroup K₂.toSubgroup :=
  hgood_of_shimura C ϕ hϕ U hUc hU π hπ fun K₁ =>
    let ⟨K₂, hK, hd⟩ := hdata K₁
    ⟨K₂, levelRegular_of_finite C hfin K₂, hK, hd⟩

/-- **Va3 Lemma 6.2.3, direction 1**, for a full model `C` with finite transitions (Va3 3.2.3 2)):
the only inputs on goodness are the generic-fibre data (L1), (L2), (L6'') at each level. -/
def inducedFullModel_of_shimura_finite (ϕ : Γ₁ →* Γ) (U : C.model.Opens)
    (hUc : IsClosed (U : Set C.model))
    (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))
    (base₁ : CompactOpenSubgroup Γ₁) (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup)
    (π : Γ(baseScheme O, ⊤)) (hπ : IsRegular π)
    (hdata : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₂ : CompactOpenSubgroup Γ,
      K₁.toSubgroup.map ϕ ≤ K₂.toSubgroup ∧ Nonempty (ShimuraGenericData C ϕ U hUc hU K₁ K₂ π))
    (hϕ : Continuous ϕ)
    (hprop : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ)))
    (hbase' : ∀ K₂ : CompactOpenSubgroup Γ, K₂.toSubgroup ≤ C.baseLevel.toSubgroup →
      K₂.toSubgroup.comap ϕ ≤ base₁.toSubgroup)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (U.ι ≫ C.structureMorphism)) :
    FullPrimeToPSourceConclusion Γ₁ T :=
  inducedFullModel' C ϕ U hUc hU base₁ hbase
    (hgood_of_shimura_finite C hfin ϕ hϕ U hUc hU π hπ hdata) hϕ hprop hbase' genericDense hsurj

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
