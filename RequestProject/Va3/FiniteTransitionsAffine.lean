import RequestProject.Va3.LevelRegularAll

/-!
# Finite transitions of a full model whose levels are affine

If the full model `M` and all its levels `M/K` are affine and the levels are locally of finite type
over `O`, then all transitions `M/H → M/H'` are finite. Hence the hypothesis of
`levelRegular_of_finite` holds, e.g. for the modular tower. The steps:

* elements with a finite orbit under a group of ring automorphisms are integral over the
  invariants (`isIntegralElem_of_finite_orbit`), so `M → M/K` is integral;
* a ring map `A → R` is integral when `A → R → B` is integral and `R → B` is injective, so the
  transitions are integral; with finite type, they are finite.
-/

noncomputable section

namespace VasiuICM.IntegralBirational

open Polynomial

/-- **Finite orbits give integrality over the invariants.** -/
theorem isIntegralElem_of_finite_orbit {A B G : Type*} [CommRing A] [CommRing B] [Group G]
    (φ : A →+* B) (act : G → B →+* B) (hmul : ∀ a b x, act (a * b) x = act b (act a x))
    (hone : ∀ x, act 1 x = x) (b : B) (hfin : (Set.range fun g => act g b).Finite)
    (hinv : ∀ y : B, (∀ g, act g y = y) → y ∈ Set.range φ) : φ.IsIntegralElem b := by
  classical
  set S := hfin.toFinset
  set P : B[X] := ∏ c ∈ S, (X - C c)
  have hPm : P.Monic := monic_prod_of_monic _ _ fun c _ => monic_X_sub_C c
  have hbS : b ∈ S := by
    rw [Set.Finite.mem_toFinset]; exact ⟨1, hone b⟩
  have hPb : P.eval b = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero hbS (by simp)
  have hinj : ∀ g, Function.Injective (act g) := fun g x y hxy => by
    have := congrArg (act g⁻¹) hxy
    rwa [← hmul, ← hmul, mul_inv_cancel, hone, hone] at this
  have himg : ∀ g, S.image (act g) = S := fun g => by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective _ (hinj g)).ge
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    rw [Set.Finite.mem_toFinset] at hc ⊢
    obtain ⟨g', rfl⟩ := hc
    exact ⟨g' * g, hmul _ _ _⟩
  have hmap : ∀ g, P.map (act g) = P := fun g => by
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    rw [← Finset.prod_image (f := fun c => X - C c) (fun x _ y _ h => hinj g h), himg g]
  have hlifts : P ∈ lifts φ := by
    rw [lifts_iff_coeff_lifts]
    intro n
    apply hinv
    intro g
    have := congrArg (fun Q => Q.coeff n) (hmap g)
    simpa [coeff_map] using this
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hlifts hPm
  exact ⟨Q, hQm, by rw [← eval_map, hQ, hPb]⟩

/-- An integral composite through an injective map. -/
theorem isIntegral_of_comp_injective {A R B : Type*} [CommRing A] [CommRing R] [CommRing B]
    (f : A →+* R) (g : R →+* B) (hg : Function.Injective g) (h : (g.comp f).IsIntegral) :
    f.IsIntegral := fun r => by
  obtain ⟨P, hm, hP⟩ := h (g r)
  exact ⟨P, hm, hg (by rw [map_zero, Polynomial.hom_eval₂]; exact hP)⟩

end VasiuICM.IntegralBirational

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
  VasiuICM.InvarianceTransfer

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)
  [IsAffine C.model] [hQ : ∀ K : CompactOpenSubgroup Γ, IsAffine (C.levels K).Q]

include hQ in
/-- **The projections to the levels are integral** when the model and the levels are affine. -/
theorem isIntegralHom_proj_of_isAffine (K : CompactOpenSubgroup Γ) :
    IsIntegralHom (C.levels K).proj := by
  have hA : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsAffineHom (C.levels.transition h) := fun _ _ _ => inferInstance
  let p := (C.levels K).proj
  have hcat : ∀ {T' : Scheme.{0}} (g : C.model ⟶ T'), (∀ i, σL C K i ≫ g = g) →
      ∃! h : (C.levels K).Q ⟶ T', p ≫ h = g := fun g hg =>
    (C.levels K).isQuotient.universal g (fun γ hγ => hg ⟨γ, hγ⟩)
  have horb := fun U hU b => proj_finite_orbits C hA K U hU b
  refine { isIntegral_app := fun U hU b => ?_ }
  refine VasiuICM.IntegralBirational.isIntegralElem_of_finite_orbit (p.app U).hom
    (fun k => (secMap (σL C K) p (proj_invariant C K) k U).hom) (fun a c x => ?_) (fun x => ?_) b
    (horb U hU b) (fun y hy => ?_)
  · rw [FiberOrbit.secMap_mul _ _ _ (σL_mul C K)]; rfl
  · rw [FiberOrbit.secMap_one _ _ _ (σL_one C K)]; rfl
  · exact InvariantQuotientScheme.exists_app_of_isQuotient p (σL C K) (proj_invariant C K) horb
      hcat U hU y hy

include hQ in
/-- **All transitions are finite** when the model and the levels are affine and the levels are
locally of finite type over `O`. -/
theorem isFinite_transition_of_isAffine
    (hT : ∀ K : CompactOpenSubgroup Γ, LocallyOfFiniteType (C.levels K).structMor)
    ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup) :
    IsFinite (C.levels.transition h) := by
  have hA : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsAffineHom (C.levels.transition h) := fun _ _ _ => inferInstance
  let t := C.levels.transition h
  let p := (C.levels H).proj
  let p' := (C.levels H').proj
  have hpt : p ≫ t = p' := C.levels.proj_transition h
  haveI : LocallyOfFiniteType ((C.levels H).structMor) := hT H
  haveI : LocallyOfFiniteType (t ≫ (C.levels H').structMor) := by
    rw [C.levels.transition_structMor h]; infer_instance
  have : LocallyOfFiniteType t := locallyOfFiniteType_of_comp t (C.levels H').structMor
  haveI : IsIntegralHom t := by
    refine { isIntegral_app := fun W hW0 => ?_ }
    have hle : p' ⁻¹ᵁ W ≤ p ⁻¹ᵁ (t ⁻¹ᵁ W) := by rw [← Scheme.Hom.comp_preimage, hpt]
    have hcomp : t.app W ≫ p.appLE (t ⁻¹ᵁ W) (p' ⁻¹ᵁ W) hle = p'.app W := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.app_eq_appLE]
      exact GeometricQuotient.appLE_congr' hpt _ _ _ _
    have hcat : ∀ {T' : Scheme.{0}} (g : C.model ⟶ T'), (∀ i, σL C H i ≫ g = g) →
        ∃! h : (C.levels H).Q ⟶ T', p ≫ h = g := fun g hg =>
      (C.levels H).isQuotient.universal g (fun γ hγ => hg ⟨γ, hγ⟩)
    have hW : IsAffineOpen (t ⁻¹ᵁ W) := IsAffineHom.isAffine_preimage W hW0
    have hinj : Function.Injective (p.app (t ⁻¹ᵁ W)) :=
      InvariantQuotientScheme.app_injective_of_isQuotient p (σL C H) (proj_invariant C H)
        (fun U hU b => proj_finite_orbits C hA H U hU b) hcat _ hW
    have heq : p ⁻¹ᵁ (t ⁻¹ᵁ W) = p' ⁻¹ᵁ W := by rw [← Scheme.Hom.comp_preimage, hpt]
    have hginj : Function.Injective (p.appLE (t ⁻¹ᵁ W) (p' ⁻¹ᵁ W) hle) := by
      rw [Scheme.Hom.appLE, show homOfLE hle = eqToHom heq.symm from Subsingleton.elim _ _]
      intro x y hxy
      apply hinj
      simp only [CommRingCat.comp_apply] at hxy
      exact (ConcreteCategory.bijective_of_isIso
        (C.model.presheaf.map (eqToHom heq.symm).op)).1 hxy
    haveI := isIntegralHom_proj_of_isAffine C H'
    refine VasiuICM.IntegralBirational.isIntegral_of_comp_injective (t.app W).hom
      (p.appLE (t ⁻¹ᵁ W) (p' ⁻¹ᵁ W) hle).hom hginj ?_
    rw [← CommRingCat.hom_comp, hcomp]; exact p'.isIntegral_app W hW0
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType t).2 ⟨inferInstance, inferInstance⟩

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
