import RequestProject.Va3.Remark3214Tower
import RequestProject.Va3.AdelicDoubleQuotientInjectivityAway

/-!
# Va3 3.2.14 for target levels with a fixed `p`-part

The prime-to-`p` levels `H_{2,p} × K₂` of a full model have intersection `H_{2,p} × φ(K₁)`; this file
restates 3.2.14 for such families through `adelicDoubleQuotientMapOfHom_eq_of_forall_away`.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {S : ShimuraDatumBoundary.{0}} (B : ShimuraTowerBoundary S)

/-- **Va3 3.2.14 for a family of target levels with a fixed `p`-part**, from inputs (A)–(E): as
`exists_closedImmersion_remark3214Hom`, with the hypothesis `⨅ 𝒦 = φ(H₁)` replaced by
`φ⁻¹(⨅ 𝒦) = H₁` and a condition after `ρ : 𝔸_f → A'` (e.g. restriction away from `p`). -/
theorem exists_closedImmersion_remark3214Hom_away
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂)
    (hφ : f.tripleMap.pairMap.hom.IsClosedImmersion)
    {ι : Type} [Preorder ι] [Nonempty ι] (𝒦 : ι → FiniteAdelicLevel G₂)
    (hmono : ∀ {i j : ι}, i ≤ j → (𝒦 i).subgroup ≤ (𝒦 j).subgroup)
    (hdir : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j)
    (h𝒦 : ∀ i, H₁.MapsTo (𝒦 i) f.tripleMap.pairMap.hom)
    {A' : Type} [CommRing A'] [Algebra ℚ A'] (ρ : RationalFiniteAdeleRing →ₐ[ℚ] A')
    (hι : Function.Injective (ρ.comp (Algebra.ofId ℚ RationalFiniteAdeleRing)))
    (h1 : (⨅ i, (𝒦 i).subgroup).comap
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) f.tripleMap.pairMap.hom) =
        H₁.subgroup)
    (h2 : ∀ k ∈ (⨅ i, (𝒦 i).subgroup), AffineGroupHopf.Points.mapAlg G₂ ρ k ∈
      Set.range (AffineGroupHopf.Hom.pointsMap (A := A') f.tripleMap.pairMap.hom))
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
  refine adelicDoubleQuotientMapOfHom_eq_of_forall_away _ _ _ hφ _
    (B.hodgeDomainMap_equivariant f.tripleMap.pairMap) hψinj 𝒦 h𝒦 hdir' ρ hι h1 h2 i₀ hrel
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
