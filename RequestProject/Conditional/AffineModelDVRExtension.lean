import RequestProject.Foundations.NormalDomainDVRExtension
import RequestProject.Conditional.GenericDominanceUniqueness
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# From discrete valuation rings to normal test schemes, for affine models

Let `O` be a domain and `f : M ⟶ Spec O` an **affine** integral model such that every point of `M`
in the fraction field of a discrete valuation ring `R` over `O` extends to `R`
(`HasDVRPointExtension f`). Then for every locally noetherian test scheme `Y`, flat over `O`, all
of whose local rings are integrally closed domains, every morphism `Y_K ⟶ M` over `O` extends to
`Y ⟶ M` (`exists_extension_of_dvrPointExtension`).

This is the classical reduction to height-one primes. The affineness of `M` replaces any purity
statement: no healthiness of `Y`, no Néron model and no abelian scheme occurs.
-/

noncomputable section

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory Limits TensorProduct

variable {O : Type} [CommRing O]

/-- **Point extension over discrete valuation rings** for a model `f : M ⟶ Spec O`: for every
discrete valuation ring `R` over `O` with fraction field `K`, every `K`-point of `M` over `O` is the
restriction of an `R`-point of `M` over `O`. -/
def HasDVRPointExtension {M : Scheme.{0}} (f : M ⟶ baseScheme O) : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra O R] [Algebra O K] [Algebra R K] [IsFractionRing R K] [IsScalarTower O R K]
    (h : Spec (.of K) ⟶ M),
    h ≫ f = Spec.map (CommRingCat.ofHom (algebraMap O K)) →
      ∃ s : Spec (.of R) ⟶ M, Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = h ∧
        s ≫ f = Spec.map (CommRingCat.ofHom (algebraMap O R))

/-- The ring form of the extension theorem on an affine test scheme `Spec A`. -/
theorem exists_extension_of_dvrPointExtension_spec_algebra [IsDomain O]
    (B A : Type) [CommRing B] [CommRing A] [Algebra O B] [Algebra O A]
    [IsNoetherianRing A] [Module.Flat O A]
    (hA : ∀ P : Ideal A, ∀ _ : P.IsMaximal, IsDomain (Localization.AtPrime P) ∧
      IsIntegrallyClosed (Localization.AtPrime P))
    (hf : HasDVRPointExtension (O := O) (M := Spec (.of B))
      (Spec.map (CommRingCat.ofHom (algebraMap O B))))
    (u : pullback (Spec.map (CommRingCat.ofHom (algebraMap O A)))
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ⟶ Spec (.of B))
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap O B)) =
      pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap O A))) :
    ∃ v : Spec (.of A) ⟶ Spec (.of B),
      v ≫ Spec.map (CommRingCat.ofHom (algebraMap O B)) =
        Spec.map (CommRingCat.ofHom (algebraMap O A)) ∧
      pullback.fst _ _ ≫ v = u := by
  let e := pullbackSpecIso O A (FractionRing O)
  obtain ⟨γ, hγ⟩ := Spec.map_surjective (e.inv ≫ u)
  have hγO : CommRingCat.ofHom (algebraMap O B) ≫ γ =
      CommRingCat.ofHom (algebraMap O (A ⊗[O] FractionRing O)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hγ, Category.assoc, hu, ← Category.assoc]
    change ((pullbackSpecIso O A (FractionRing O)).inv ≫ pullback.fst _ _) ≫ _ = _
    rw [pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let g : B →ₐ[O] A ⊗[O] FractionRing O :=
    { γ.hom with
      commutes' := fun o => congrArg (fun φ => φ.hom o) hγO }
  have hDVR : ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
      [Algebra O R] [Algebra O L] [Algebra R L] [IsFractionRing R L] [IsScalarTower O R L]
      (h : B →ₐ[O] L), ∃ s : B →ₐ[O] R, ∀ b, algebraMap R L (s b) = h b := by
    intro R L _ _ _ _ _ _ _ _ _ h
    obtain ⟨s, hs₁, hs₂⟩ := hf R L (Spec.map (CommRingCat.ofHom h.toRingHom)) (by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) h.comp_algebraMap)
    obtain ⟨σ, rfl⟩ := Spec.map_surjective s
    rw [← Spec.map_comp] at hs₁ hs₂
    have h₁ := Spec.map_injective hs₁
    have h₂ := Spec.map_injective hs₂
    exact ⟨{ σ.hom with commutes' := fun o => congrArg (fun φ => φ.hom o) h₂ },
      fun b => congrArg (fun φ => φ.hom b) h₁⟩
  obtain ⟨φ, hφ⟩ := NormalDVR.exists_algHom_lift_tensor_fractionRing hA hDVR g
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), ?_, ?_⟩
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) φ.comp_algebraMap
  · rw [← cancel_epi e.inv, ← hγ, ← Category.assoc]
    change ((pullbackSpecIso O A (FractionRing O)).inv ≫ pullback.fst _ _) ≫ _ = _
    rw [pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    ext b
    exact hφ b

/-- The extension theorem for an affine open piece `j : Spec A ⟶ Y` of the test scheme. -/
theorem exists_extension_of_dvrPointExtension_chart [IsDomain O] {M : Scheme.{0}} [IsAffine M]
    (f : M ⟶ baseScheme O) (hf : HasDVRPointExtension f) {Y : Scheme.{0}}
    (fY : Y ⟶ baseScheme O) [IsLocallyNoetherian Y] [Flat fY]
    (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y))
    (u : genericFibre fY ⟶ M) (hu : u ≫ f = genericFibreProj fY ≫ fY)
    (A : CommRingCat.{0}) (j : Spec A ⟶ Y) [IsOpenImmersion j] :
    ∃ v : Spec A ⟶ M, v ≫ f = j ≫ fY ∧
      genericFibreProj (j ≫ fY) ≫ v = genericFibreMap (fN := fY) j rfl ≫ u := by
  -- replace `M` by `Spec B`
  let B : CommRingCat.{0} := Γ(M, ⊤)
  let e : M ≅ Spec B := M.isoSpec
  obtain ⟨β, hβ⟩ := Spec.map_surjective (R := CommRingCat.of O) (S := B) (e.inv ≫ f)
  obtain ⟨α, hα⟩ := Spec.map_surjective (R := CommRingCat.of O) (S := A) (j ≫ fY)
  let : Algebra O B := β.hom.toAlgebra
  let : Algebra O A := α.hom.toAlgebra
  have hβ' : Spec.map (CommRingCat.ofHom (algebraMap O B)) = e.inv ≫ f := hβ
  have hα' : Spec.map (CommRingCat.ofHom (algebraMap O A)) = j ≫ fY := hα
  have : Module.Flat O A := by
    have h : Flat (Spec.map α) := by rw [hα]; infer_instance
    exact Flat.SpecMap_iff.mp h
  have : IsLocallyNoetherian (Spec A) := isLocallyNoetherian_of_isOpenImmersion j
  have : IsNoetherianRing A := isLocallyNoetherian_Spec.mp inferInstance
  have hA : ∀ P : Ideal A, ∀ _ : P.IsMaximal, IsDomain (Localization.AtPrime P) ∧
      IsIntegrallyClosed (Localization.AtPrime P) := by
    intro P hP
    let x : Spec A := ⟨P, hP.isPrime⟩
    let ε : (Y.presheaf.stalk (j x)) ≃+* Localization.AtPrime P :=
      ((asIso (j.stalkMap x)).commRingCatIsoToRingEquiv).trans
        (StructureSheaf.stalkIso A x).symm.toRingEquiv
    obtain ⟨h₁, h₂⟩ := hY (j x)
    exact ⟨ε.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv ε⟩
  have hf' : HasDVRPointExtension (O := O) (M := Spec (.of B))
      (Spec.map (CommRingCat.ofHom (algebraMap O B))) := by
    intro R K _ _ _ _ _ _ _ _ _ h hh
    obtain ⟨s, hs₁, hs₂⟩ := hf R K (h ≫ e.inv) (by rw [Category.assoc, ← hβ']; exact hh)
    refine ⟨s ≫ e.hom, ?_, ?_⟩
    · rw [← Category.assoc, hs₁, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [hβ', Category.assoc, Iso.hom_inv_id_assoc, hs₂]
  -- the generic fibre of `Spec A` with the literal algebra maps
  let c : pullback (Spec.map (CommRingCat.ofHom (algebraMap O A)))
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ≅
      genericFibre (j ≫ fY) := pullback.congrHom hα' rfl
  have hc : c.hom ≫ genericFibreProj (j ≫ fY) = pullback.fst _ _ := by
    change (pullback.congrHom _ _).hom ≫ pullback.fst _ _ = _
    rw [pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
  obtain ⟨v, hv₁, hv₂⟩ := exists_extension_of_dvrPointExtension_spec_algebra (O := O) B A hA hf'
    (c.hom ≫ genericFibreMap (fN := fY) j rfl ≫ u ≫ e.hom) (by
      refine Eq.trans ?_ (congrArg (pullback.fst _ _ ≫ ·) hα'.symm)
      rw [hβ']
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [hu, genericFibreMap_proj_assoc, ← Category.assoc, hc])
  refine ⟨v ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, ← hβ', hv₁, hα']
  · rw [← cancel_epi c.hom, ← Category.assoc, hc, ← Category.assoc, hv₂]
    simp

/-- **Extension over normal flat locally noetherian test schemes.** An affine model with the point
extension property for discrete valuation rings has the existence half of Vasiu's extension
property for every locally noetherian `Y` flat over `O` whose local rings are integrally closed
domains. -/
theorem exists_extension_of_dvrPointExtension [IsDomain O] {M : Scheme.{0}} [IsAffine M]
    (f : M ⟶ baseScheme O) (hf : HasDVRPointExtension f) {Y : Scheme.{0}}
    (fY : Y ⟶ baseScheme O) [IsLocallyNoetherian Y] [Flat fY]
    (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y))
    (u : genericFibre fY ⟶ M) (hu : u ≫ f = genericFibreProj fY ≫ fY) :
    ∃ v : Y ⟶ M, v ≫ f = fY ∧ genericFibreProj fY ≫ v = u := by
  have : IsSeparated f := inferInstance
  let 𝒰 := Y.affineCover
  have hloc : ∀ i : 𝒰.I₀, ∃ v : 𝒰.X i ⟶ M, v ≫ f = 𝒰.f i ≫ fY ∧
      genericFibreProj (𝒰.f i ≫ fY) ≫ v = genericFibreMap (fN := fY) (𝒰.f i) rfl ≫ u :=
    fun i => exists_extension_of_dvrPointExtension_chart f hf fY hY u hu _ (𝒰.f i)
  choose v hv₁ hv₂ using hloc
  have hglue : ∀ i k : 𝒰.I₀, pullback.fst (𝒰.f i) (𝒰.f k) ≫ v i =
      pullback.snd (𝒰.f i) (𝒰.f k) ≫ v k := by
    intro i k
    let p := pullback.fst (𝒰.f i) (𝒰.f k)
    let q := pullback.snd (𝒰.f i) (𝒰.f k)
    have hpq : p ≫ 𝒰.f i = q ≫ 𝒰.f k := pullback.condition
    let fW := p ≫ 𝒰.f i ≫ fY
    have hq : q ≫ 𝒰.f k ≫ fY = fW := by
      rw [← Category.assoc, ← hpq, Category.assoc]
    have : Flat fW := inferInstance
    apply SchematicDominance.hom_ext_of_isSeparated f
      (by rw [Category.assoc, Category.assoc, hv₁, hv₁]; exact hq.symm) (genericFibreProj fW)
    have h₁ : genericFibreProj fW ≫ p ≫ v i =
        genericFibreMap (fN := fY) (p ≫ 𝒰.f i) (by rw [Category.assoc]) ≫ u := by
      rw [← Category.assoc, ← genericFibreMap_proj (fN := 𝒰.f i ≫ fY) p rfl, Category.assoc, hv₂,
        ← Category.assoc, ← genericFibreMap_comp]
    have h₂ : genericFibreProj fW ≫ q ≫ v k =
        genericFibreMap (fN := fY) (q ≫ 𝒰.f k) (by rw [Category.assoc, hq]) ≫ u := by
      rw [← Category.assoc, ← genericFibreMap_proj (fN := 𝒰.f k ≫ fY) q hq, Category.assoc, hv₂,
        ← Category.assoc, ← genericFibreMap_comp]
    exact h₁.trans ((congrArg (· ≫ u) (genericFibreMap_congr _ _ hpq)).trans h₂.symm)
  refine ⟨𝒰.glueMorphisms v hglue, ?_, ?_⟩
  · refine Scheme.Cover.hom_ext 𝒰 _ _ fun i => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc, hv₁]
  · -- test on the open cover of `Y_K` pulled back from `𝒰`
    refine Scheme.Cover.hom_ext (𝒰.pullback₁ (genericFibreProj fY)) _ _ fun i => ?_
    change pullback.fst (genericFibreProj fY) (𝒰.f i) ≫ _ = pullback.fst _ _ ≫ u
    rw [← Category.assoc, pullback.condition, Category.assoc, Scheme.Cover.ι_glueMorphisms]
    let w : pullback (genericFibreProj fY) (𝒰.f i) ⟶ genericFibre (𝒰.f i ≫ fY) :=
      pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ genericFibreStruct fY) (by
        rw [Category.assoc, ← genericFibre_condition, ← Category.assoc, ← Category.assoc,
          pullback.condition])
    have hw₁ : w ≫ genericFibreProj (𝒰.f i ≫ fY) = pullback.snd _ _ := pullback.lift_fst _ _ _
    have hw₂ : w ≫ genericFibreMap (fN := fY) (𝒰.f i) rfl = pullback.fst _ _ := by
      apply genericFibre_hom_ext
      · rw [Category.assoc, genericFibreMap_proj, ← Category.assoc, hw₁, pullback.condition]
      · rw [Category.assoc, genericFibreMap_struct]
        exact pullback.lift_snd _ _ _
    rw [← hw₁, Category.assoc, hv₂, ← Category.assoc, hw₂]

end VasiuICM.ICMGeometry
#print axioms VasiuICM.ICMGeometry.exists_extension_of_dvrPointExtension
