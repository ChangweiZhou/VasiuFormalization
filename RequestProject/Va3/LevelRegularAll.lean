import RequestProject.Va3.IsGoodFullPrimeToP
import RequestProject.Va3.InvariantQuotientScheme
import RequestProject.Va3.FiniteOrbits
import RequestProject.Va3.SectionContinuity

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

include hfin in
/-- **Open stabilisers** of sections of `M` over preimages of affine opens of any level. -/
theorem proj_isOpen_stab (K : CompactOpenSubgroup Γ) (W : (C.levels K).Q.Opens)
    (hW : IsAffineOpen W) (b : Γ(C.model, (C.levels K).proj ⁻¹ᵁ W)) :
    IsOpen {k : K.toSubgroup | secMap (σL C K)
      (C.levels K).proj (proj_invariant C K) k W b = b} := by
  haveI : ∀ {i j : LevelsBelow K} (h : i ⟶ j),
      IsAffineHom ((belowLevelDiagram C.levels K).map h) := fun {i j} h => by
    have := hfin (H := i.1) (H' := j.1) (leOfHom h)
    show IsAffineHom (C.levels.transition (leOfHom h)); infer_instance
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

include hfin in
theorem proj_finite_orbits (K : CompactOpenSubgroup Γ) (W : (C.levels K).Q.Opens)
    (hW : IsAffineOpen W) (b : Γ(C.model, (C.levels K).proj ⁻¹ᵁ W)) :
    (Set.range fun k => secMap (σL C K)
      (C.levels K).proj (proj_invariant C K) k W b).Finite := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 K.isCompact'
  exact FiberOrbit.finite_range_secMap _ _ (proj_invariant C K)
    (σL_one C K) (σL_mul C K) W b
    (proj_isOpen_stab C hfin K W hW b)

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
