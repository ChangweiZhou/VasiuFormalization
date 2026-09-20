import RequestProject.Concrete.GlobalFpqcTorsorQuotient

/-!
# The graph sections of an affine finite-group torsor cover the fibre square

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.4.5: a quotient of a scheme by a finite group and
  the torsor property of the quotient morphism.
* `Va3_src/Va3_2003.tex`, 6.1.2: the degree-two Hodge-cover morphism
  `ν₁ : 𝓜₁ ⟶ 𝓜`.

## What is proved here

`RequestProject/Concrete/GlobalFpqcTorsorQuotient.lean` proves that the graph
sections of an affine finite-group torsor are *jointly epimorphic*.  Here the
same torsor datum is shown to give the stronger **topological** statement that
the graph sections are *jointly surjective on points*:

* `exists_mem_range_specMap_torsorComponent` — every point of
  `Spec (A ⊗_{A^Γ} A)` lies in the image of one of the `Γ` components of the
  torsor map, because `A ⊗_{A^Γ} A ≅ ∏_Γ A` and the prime spectrum of a finite
  product of rings is the disjoint union of the prime spectra
  (`PrimeSpectrum.sigmaToPi_bijective`);
* `exists_mem_range_torsorGraph_quotientProj` — therefore the graph sections
  `x ↦ (x, γ · x)` of the finite group action cover
  `Spec A ×_{Spec A^Γ} Spec A`.

This is the affine base case of the degree-two torsor property used for the
compact quotient of Va3 Lemma 6.2.3.
-/

universe u v

namespace VasiuICM.FiniteGroupQuotient

open TensorProduct AlgebraicGeometry CategoryTheory Limits VasiuICM.FiniteLevel

/-! ## 1. The components of the torsor map are jointly surjective -/

section Components

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {Γ : Type u} [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]

/-- **The `Γ` components of the torsor map are jointly surjective on points.**

If `A ⊗_R A → ∏_Γ A` is bijective then every prime of `A ⊗_R A` is the
contraction of a prime of `A` along one of the components `a ⊗ b ↦ a · γ • b`:
the prime spectrum of the finite product `∏_Γ A` is the disjoint union of the
`Γ` copies of `Spec A` (`PrimeSpectrum.sigmaToPi_bijective`). -/
theorem exists_mem_range_specMap_torsorComponent [Finite Γ] (h : IsFiniteGroupTorsor R A Γ)
    (z : ↥(Spec (CommRingCat.of (A ⊗[R] A)))) :
    ∃ γ : Γ, z ∈ Set.range (Spec.map (CommRingCat.ofHom
      (torsorComponent (R := R) (A := A) γ))).base := by
  classical
  set e : (A ⊗[R] A) ≃+* (Γ → A) := torsorRingEquiv h with he
  obtain ⟨⟨γ, q⟩, hq⟩ := (PrimeSpectrum.sigmaToPi_bijective (fun _ : Γ => A)).2
    (PrimeSpectrum.comap (e.symm : (Γ → A) →+* (A ⊗[R] A)) z)
  refine ⟨γ, q, ?_⟩
  have hcomp : (torsorComponent (R := R) (A := A) γ) =
      (Pi.evalRingHom (fun _ : Γ => A) γ).comp (e : (A ⊗[R] A) →+* (Γ → A)) := rfl
  have hsymm : ((e.symm : (Γ → A) →+* (A ⊗[R] A)).comp (e : (A ⊗[R] A) →+* (Γ → A))) =
      RingHom.id (A ⊗[R] A) :=
    RingHom.ext fun x => e.symm_apply_apply x
  show (Spec.map (CommRingCat.ofHom (torsorComponent (R := R) (A := A) γ))).base q = z
  rw [Spec.map_apply]
  show PrimeSpectrum.comap (torsorComponent (R := R) (A := A) γ) q = z
  rw [hcomp, PrimeSpectrum.comap_comp_apply]
  show PrimeSpectrum.comap (e : (A ⊗[R] A) →+* (Γ → A))
      (PrimeSpectrum.sigmaToPi (fun _ : Γ => A) ⟨γ, q⟩) = z
  rw [hq, ← PrimeSpectrum.comap_comp_apply, hsymm, PrimeSpectrum.comap_id]

end Components

/-! ## 2. The graph sections cover the fibre square -/

section Affine

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type u) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- The `γ`-component of the torsor map is, read through
`Spec (A ⊗_{A^Γ} A) ≅ Spec A ×_{Spec A^Γ} Spec A`, exactly the `γ⁻¹`-graph
section of the action.  (This is the computation inside
`isGlobalFpqcTorsor_quotientProj`, isolated as a lemma.) -/
theorem specMap_torsorComponent_pullbackSpecIso_inv (γ : Γ) :
    Spec.map (CommRingCat.ofHom
        (torsorComponent (R := invariantSubalgebra O A Γ) (A := A) γ)) ≫
      (pullbackSpecIso (invariantSubalgebra O A Γ) A A).inv =
      torsorGraph (quotientProj O A Γ) ((specAction O A Γ γ⁻¹).toHom)
        (quotientProj_invariant O A Γ γ⁻¹) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullbackSpecIso_inv_fst, specMap_torsorComponent_includeLeft]
    exact (torsorGraph_fst _ _ _).symm
  · rw [Category.assoc, pullbackSpecIso_inv_snd, specMap_torsorComponent_includeRight]
    refine Eq.trans ?_ (torsorGraph_snd (quotientProj O A Γ)
      ((specAction O A Γ γ⁻¹).toHom) (quotientProj_invariant O A Γ γ⁻¹)).symm
    rw [specAction_toHom]
    congr 1
    ext a
    show γ • a = γ⁻¹⁻¹ • a
    rw [inv_inv]

variable {O A Γ}

/-- **The graph sections of an affine fpqc finite-group torsor cover the fibre
square.**

Every point of `Spec A ×_{Spec A^Γ} Spec A` lies on the graph `x ↦ (x, γ · x)`
of some group element.  This is the topological form of the torsor property
`Spec A ×_{Spec A^Γ} Spec A ≅ Γ × Spec A`. -/
theorem exists_mem_range_torsorGraph_quotientProj [Finite Γ]
    (h : IsFpqcFreeQuotientAction O A Γ)
    (z : ↥(pullback (quotientProj O A Γ) (quotientProj O A Γ))) :
    ∃ γ : Γ, z ∈ Set.range (torsorGraph (quotientProj O A Γ) ((specAction O A Γ γ).toHom)
      (quotientProj_invariant O A Γ γ)).base := by
  classical
  set R := invariantSubalgebra O A Γ with hR
  obtain ⟨γ, w, hw⟩ := exists_mem_range_specMap_torsorComponent (R := R) (A := A) (Γ := Γ)
    h.torsor (((pullbackSpecIso R A A).hom).base z)
  refine ⟨γ⁻¹, w, ?_⟩
  have hgraph := specMap_torsorComponent_pullbackSpecIso_inv O A Γ γ
  have := congrArg (fun (m : _ ⟶ pullback (quotientProj O A Γ) (quotientProj O A Γ)) => m.base w)
    hgraph
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
  rw [← this, hw]
  show ((pullbackSpecIso R A A).hom ≫ (pullbackSpecIso R A A).inv).base z = z
  rw [Iso.hom_inv_id]
  rfl

end Affine

end VasiuICM.FiniteGroupQuotient
