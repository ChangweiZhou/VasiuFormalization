import RequestProject.Va3.AdelicDoubleQuotientInjectivity
import RequestProject.Va3.ComplexPointsSuffice
import RequestProject.Va3.Remark3214

/-!
# Va3 3.2.14 ([De1, 1.15]) for the Shimura tower boundary, from listed inputs

For a finite map `f` of quadruples whose group map is a closed immersion, take a family `𝒦` of
target levels, directed and with intersection the image of the source level. The comparison
morphisms `Sh_{H₁}(G₁,X₁) → Sh_{K}(G₂,X₂) ×_{E₂} E₁` (`remark3214Hom`) form a tower, and one of
them is a closed immersion, given these inputs, each stated as a hypothesis:

* (A) [Va3 §2.4] each comparison morphism is finite and unramified;
* (B) [De2 5.4] the comparison morphisms are compatible with the level changes;
* (C) `Sh_{H₁}(G₁,X₁)` is of finite type over `E₁` and each `Sh_K(G₂,X₂)` is separated;
* (D) `X₁ → X₂` is injective;
* (E) proper discontinuity: at one level of `𝒦`, the rational elements relating two points
  form a finite set (centre-free form of [De1, 1.15]);

together with the boundary inputs of `ShimuraTowerBoundary` (complex uniformization and its
compatibility with level changes and with the finite map). The proof: Noetherian stabilisation
(`exists_level_identified_forall`), complex points suffice (`ComplexPointsSuffice`), the
uniformization, and infinite-level injectivity on double cosets
(`adelicDoubleQuotientMapOfHom_eq_of_forall`).
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {S : ShimuraDatumBoundary.{0}} (B : ShimuraTowerBoundary S)

/-- The target of the comparison morphism at level `K`. -/
abbrev towerTarget {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) (K : FiniteAdelicLevel G₂) :=
  pullback (B.genericShimuraVariety G₂ K X₂ (S.reflexField X₂) v₂).structureMorphism
    f.genericBaseMap

/-- **Va3 3.2.14 for the tower boundary, from inputs (A)–(E).** -/
theorem exists_closedImmersion_remark3214Hom
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂)
    (hφ : f.tripleMap.pairMap.hom.IsClosedImmersion)
    {ι : Type} [Preorder ι] [Nonempty ι] (𝒦 : ι → FiniteAdelicLevel G₂)
    (hmono : ∀ {i j : ι}, i ≤ j → (𝒦 i).subgroup ≤ (𝒦 j).subgroup)
    (hdir : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j)
    (h𝒦 : ∀ i, H₁.MapsTo (𝒦 i) f.tripleMap.pairMap.hom)
    (hinf : (⨅ i, (𝒦 i).subgroup) = H₁.subgroup.map
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) f.tripleMap.pairMap.hom))
    -- (A)
    [hfin : ∀ i, IsFinite (remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i))]
    [hunr : ∀ i, FormallyUnramified (remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i))]
    -- (B)
    (hlevel : ∀ {i j : ι} (hij : i ≤ j),
      remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i) ≫ pullback.fst _ _ ≫
          B.levelChange G₂ X₂ v₂ (hmono hij) =
        remark3214Hom B.toModelGeometryBoundary f (𝒦 j) (h𝒦 j) ≫ pullback.fst _ _)
    -- (C)
    [LocallyOfFiniteType (B.genericShimuraVariety G₁ H₁ X₁ _ v₁).structureMorphism]
    [QuasiCompact (B.genericShimuraVariety G₁ H₁ X₁ _ v₁).structureMorphism]
    [∀ i, IsSeparated (B.genericShimuraVariety G₂ (𝒦 i) X₂ _ v₂).structureMorphism]
    -- (D)
    (hψinj : Function.Injective (B.hodgeDomainMap f.tripleMap.pairMap))
    -- (E)
    (i₀ : ι) (hrel : ∀ (x y : (B.hodgeDomain G₂ X₂).carrier)
      (g h : G₂.Points RationalFiniteAdeleRing),
      (adelicRelating (B.hodgeDomain G₂ X₂) (𝒦 i₀) x y g h).Finite) :
    ∃ i, IsClosedImmersion (remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i)) := by
  set V₁ := B.genericShimuraVariety G₁ H₁ X₁ _ v₁
  set k := FractionRing v₁.localRing
  set sX : V₁.carrier ⟶ Spec (CommRingCat.of k) := V₁.structureMorphism
  set bp : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of k) := B.basePoint v₁
  set σ : k →+* ℂ := (Spec.preimage bp).hom
  have hσ : Spec.map (CommRingCat.ofHom σ) = bp := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  set Y : ι → Scheme := fun i =>
    pullback (B.genericShimuraVariety G₂ (𝒦 i) X₂ (S.reflexField X₂) v₂).structureMorphism
      (FiniteShimuraQuadrupleMap.withTargetLevel f (𝒦 i) (h𝒦 i)).genericBaseMap
  set sY : ∀ i, Y i ⟶ Spec (CommRingCat.of k) := fun i => pullback.snd _ _
  set F : ∀ i, V₁.carrier ⟶ Y i := fun i => remark3214Hom B.toModelGeometryBoundary f (𝒦 i) (h𝒦 i)
  have hF : ∀ i, F i ≫ sY i = sX := fun i =>
    (B.finiteMapFunctoriality (FiniteShimuraQuadrupleMap.withTargetLevel f (𝒦 i) (h𝒦 i))).commutes
  set t : ∀ {i j : ι}, i ≤ j → (Y i ⟶ Y j) := fun {i j} hij =>
    pullback.map _ _ _ _ (B.levelChange G₂ X₂ v₂ (hmono hij)) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, B.levelChange_over]) (by simp; rfl)
  have ht : ∀ {i j : ι} (hij : i ≤ j), F i ≫ t hij = F j := by
    intro i j hij
    apply pullback.hom_ext
    · simpa [t, F] using hlevel hij
    · simp only [t, F, Category.assoc, pullback.lift_snd, Category.comp_id]
      exact (hF i).trans (hF j).symm
  haveI hlft : LocallyOfFiniteType sX := ‹LocallyOfFiniteType V₁.structureMorphism›
  haveI hqc : QuasiCompact sX := ‹QuasiCompact V₁.structureMorphism›
  haveI : IsLocallyNoetherian V₁.carrier := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace V₁.carrier := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsLocallyNoetherian (pullback sX sX) := inferInstance
  haveI : CompactSpace ↥(pullback sX sX) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst sX sX)
  haveI : AlgebraicGeometry.IsNoetherian (pullback sX sX) := AlgebraicGeometry.IsNoetherian.mk
  haveI : ∀ i, IsSeparated (sY i) := fun i =>
    (inferInstance : IsSeparated (pullback.snd
      (B.genericShimuraVariety G₂ (𝒦 i) X₂ (S.reflexField X₂) v₂).structureMorphism
      (FiniteShimuraQuadrupleMap.withTargetLevel f (𝒦 i) (h𝒦 i)).genericBaseMap))
  refine exists_isClosedImmersion_of_tower_of_points σ sX Y sY F hF hdir t ht ?_
  intro a b ha hb hab
  have ha' : a ≫ V₁.structureMorphism = B.basePoint v₁ := ha.trans hσ
  have hb' : b ≫ V₁.structureMorphism = B.basePoint v₁ := hb.trans hσ
  set U₁ := B.uniformization G₁ H₁ X₁ v₁
  set qa := U₁.symm ⟨a, ha'⟩
  set qb := U₁.symm ⟨b, hb'⟩
  have hqa : (U₁ qa).1 = a := congrArg Subtype.val (U₁.apply_symm_apply _)
  have hqb : (U₁ qb).1 = b := congrArg Subtype.val (U₁.apply_symm_apply _)
  have hdir' : Directed (· ≥ ·) (fun i => (𝒦 i).subgroup) := by
    intro i j
    obtain ⟨k, hki, hkj⟩ := hdir i j
    exact ⟨k, hmono hki, hmono hkj⟩
  suffices hq : qa = qb by
    rw [← hqa, ← hqb, hq]
  refine adelicDoubleQuotientMapOfHom_eq_of_forall _ _ _ hφ _
    (B.hodgeDomainMap_equivariant f.tripleMap.pairMap) hψinj 𝒦 h𝒦 hdir' hinf i₀ hrel
    qa qb fun i => ?_
  apply (B.uniformization G₂ (𝒦 i) X₂ v₂).injective
  apply Subtype.ext
  have e : ∀ (c : Spec (CommRingCat.of ℂ) ⟶ V₁.carrier) (q) (hc : (U₁ q).1 = c),
      (B.uniformization G₂ (𝒦 i) X₂ v₂ (adelicDoubleQuotientMapOfHom _ _
        f.tripleMap.pairMap.hom (B.hodgeDomainMap f.tripleMap.pairMap)
        (B.hodgeDomainMap_equivariant f.tripleMap.pairMap) (h𝒦 i) q)).1 =
        c ≫ F i ≫ pullback.fst _ _ := by
    intro c q hc
    have := (B.uniformization_finiteMap
      (FiniteShimuraQuadrupleMap.withTargetLevel f (𝒦 i) (h𝒦 i)) q).symm
    rw [hc] at this
    exact this
  rw [e a qa hqa, e b qb hqb, ← Category.assoc, hab i, Category.assoc]

end VasiuICM.Va3
