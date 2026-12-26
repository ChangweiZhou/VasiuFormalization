import RequestProject.Va3.ShimuraPrimeToPTower
import RequestProject.Va3.Remark3215GenericFamily
import RequestProject.Va3.PrimeToPLevelFamily

/-!
# The product form `H_p × K` of the prime-to-`p` levels, and 3.2.15 at prime-to-`p` levels

`PrimeToPLevelLink` records that the full adelic levels of two prime-to-`p` towers are of the form
`H_{i,p} × K` (Va3 3.2.1, 3.2.3), through: an algebra map `ρ : 𝔸_f → A'` with `ℚ ↪ A'` (restriction away
from `p`), embeddings `ιᵢ : Γᵢ → Gᵢ(A')` compatible with `φ` and `ϕ`, the restriction of a level
`P₂.level K` lying in `ι₂(K)`, and `φ⁻¹(H_{2,p} × K₂) = H_{1,p} × K₁` when `ϕ⁻¹ K₂ = K₁` (the
`p`-adic hypothesis `f(G₁(ℚ_p)) ∩ H_{2,p} = f(H_{1,p})` of Va3 3.4.1.1).

With it, a family `K₂` with `ϕ⁻¹ K₂ = K₁` and intersection `ϕ(K₁)` gives the hypotheses (h1), (h2)
of `remark3215_generic_of_family` for the levels `P₂.level K₂`.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteLevel

variable {S : ShimuraDatumBoundary.{0}} {B : ShimuraTowerBoundary S}
  {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : S.Datum}
  {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
  {Γ₁ Γ₂ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂]

/-- **The product form of the prime-to-`p` levels** of two towers (Va3 3.2.1, 3.2.3, 3.4.1.1). -/
structure PrimeToPLevelLink (P₁ : PrimeToPShimuraTower B G₁ X₁ v₁ Γ₁)
    (P₂ : PrimeToPShimuraTower B G₂ X₂ v₂ Γ₂) (φ : AffineGroupHopf.Hom G₁ G₂)
    (A' : Type) [CommRing A'] [Algebra ℚ A'] where
  ϕ : Γ₁ →* Γ₂
  ρ : RationalFiniteAdeleRing →ₐ[ℚ] A'
  hι : Function.Injective (ρ.comp (Algebra.ofId ℚ RationalFiniteAdeleRing))
  ι₁ : Γ₁ →* G₁.Points A'
  ι₂ : Γ₂ →* G₂.Points A'
  ι₂_injective : Function.Injective ι₂
  nat : ∀ x, ι₂ (ϕ x) = AffineGroupHopf.Hom.pointsMap φ (ι₁ x)
  /-- The prime-to-`p` part of `P₂.level K` is `K`. -/
  res_mem : ∀ (K : CompactOpenSubgroup Γ₂) (x : G₂.Points RationalFiniteAdeleRing),
    x ∈ (P₂.level K).subgroup → AffineGroupHopf.Points.mapAlg G₂ ρ x ∈ ι₂ '' (K : Set Γ₂)
  /-- `φ⁻¹(H_{2,p} × K₂) = H_{1,p} × K₁` when `ϕ⁻¹ K₂ = K₁`. -/
  comap_level : ∀ (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ₂),
    K₂.toSubgroup.comap ϕ = K₁.toSubgroup →
      (P₂.level K₂).subgroup.comap (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) φ) =
        (P₁.level K₁).subgroup

namespace PrimeToPLevelLink

variable {P₁ : PrimeToPShimuraTower B G₁ X₁ v₁ Γ₁} {P₂ : PrimeToPShimuraTower B G₂ X₂ v₂ Γ₂}
  {φ : AffineGroupHopf.Hom G₁ G₂} {A' : Type} [CommRing A'] [Algebra ℚ A']
  (L : PrimeToPLevelLink P₁ P₂ φ A')

/-- (h1) for a family of prime-to-`p` levels. -/
theorem comap_iInf {ι : Type} [Nonempty ι] (K₁ : CompactOpenSubgroup Γ₁)
    (𝒦 : ι → CompactOpenSubgroup Γ₂) (h𝒦 : ∀ i, (𝒦 i).toSubgroup.comap L.ϕ = K₁.toSubgroup) :
    (⨅ i, (P₂.level (𝒦 i)).subgroup).comap
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) φ) = (P₁.level K₁).subgroup := by
  rw [Subgroup.comap_iInf]
  simp only [L.comap_level K₁ _ (h𝒦 _), iInf_const]

/-- (h2) for a family of prime-to-`p` levels with intersection `ϕ(K₁)`. -/
theorem mapAlg_mem_range {ι : Type} [Nonempty ι] (K₁ : CompactOpenSubgroup Γ₁)
    (𝒦 : ι → CompactOpenSubgroup Γ₂) (hinf : (⨅ i, (𝒦 i).toSubgroup) = K₁.toSubgroup.map L.ϕ)
    (k : G₂.Points RationalFiniteAdeleRing) (hk : k ∈ ⨅ i, (P₂.level (𝒦 i)).subgroup) :
    AffineGroupHopf.Points.mapAlg G₂ L.ρ k ∈
      Set.range (AffineGroupHopf.Hom.pointsMap (A := A') φ) := by
  rw [Subgroup.mem_iInf] at hk
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨y, -, hy⟩ := L.res_mem _ k (hk i₀)
  have hyall : y ∈ ⨅ i, (𝒦 i).toSubgroup := by
    rw [Subgroup.mem_iInf]
    intro i
    obtain ⟨y', hy', hy'e⟩ := L.res_mem _ k (hk i)
    rw [show y = y' from L.ι₂_injective (hy.trans hy'e.symm)]
    exact hy'
  rw [hinf] at hyall
  obtain ⟨z, -, rfl⟩ := hyall
  exact ⟨L.ι₁ z, by rw [← L.nat, hy]⟩

/-- **Va3 3.2.15, generic part, at prime-to-`p` levels.** For a prime-to-`p` level `K₁` of `G₁` and
`K₀ ⊇ ϕ(K₁)` of `G₂`, there is a prime-to-`p` level `K₂ ⊆ K₀` with `ϕ⁻¹ K₂ = K₁` at which
`Sh_{H_{1,p} × K₁}(G₁) → Sh_{H_{2,p} × K₂}(G₂)_{E₁}` is an open and closed immersion, from inputs (A)–(F)
of `remark3215_generic_of_family` and the product form of the levels. -/
theorem remark3215_generic_primeToP [T2Space Γ₂] {H₂ : FiniteAdelicLevel G₂}
    (K₁ : CompactOpenSubgroup Γ₁) (K₀ : CompactOpenSubgroup Γ₂)
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ (P₁.level K₁) H₂ v₁ v₂)
    (L : PrimeToPLevelLink P₁ P₂ f.tripleMap.pairMap.hom A')
    (hϕc : Continuous L.ϕ) (hind : Topology.IsInducing L.ϕ)
    (hbasis : ∀ s ∈ nhds (1 : Γ₂), ∃ K : CompactOpenSubgroup Γ₂, (K : Set Γ₂) ⊆ s)
    (hmaps : K₁.toSubgroup.map L.ϕ ≤ K₀.toSubgroup)
    (hφ : f.tripleMap.pairMap.hom.IsClosedImmersion)
    (hK₀H₂ : (P₂.level K₀).subgroup ≤ H₂.subgroup)
    (hA : ∀ (K : FiniteAdelicLevel G₂) (hK : (P₁.level K₁).MapsTo K f.tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₂.level K₀).subgroup →
        IsFinite (remark3214Hom B.toModelGeometryBoundary f K hK) ∧
        FormallyUnramified (remark3214Hom B.toModelGeometryBoundary f K hK))
    (hB : ∀ (K K' : FiniteAdelicLevel G₂) (hK : (P₁.level K₁).MapsTo K f.tripleMap.pairMap.hom)
      (hK' : (P₁.level K₁).MapsTo K' f.tripleMap.pairMap.hom) (hle : K.subgroup ≤ K'.subgroup),
      K.IsCompactOpen → K'.IsCompactOpen → K'.subgroup ≤ (P₂.level K₀).subgroup →
      remark3214Hom B.toModelGeometryBoundary f K hK ≫ pullback.fst _ _ ≫
          B.levelChange G₂ X₂ v₂ hle =
        remark3214Hom B.toModelGeometryBoundary f K' hK' ≫ pullback.fst _ _)
    [LocallyOfFiniteType (B.genericShimuraVariety G₁ (P₁.level K₁) X₁ _ v₁).structureMorphism]
    [QuasiCompact (B.genericShimuraVariety G₁ (P₁.level K₁) X₁ _ v₁).structureMorphism]
    (hC : ∀ K : FiniteAdelicLevel G₂, K.IsCompactOpen → K.subgroup ≤ (P₂.level K₀).subgroup →
      IsSeparated (B.genericShimuraVariety G₂ K X₂ _ v₂).structureMorphism)
    (hC' : ∀ K : FiniteAdelicLevel G₂, K.IsCompactOpen → K.subgroup ≤ (P₂.level K₀).subgroup →
      LocallyOfFiniteType (B.genericShimuraVariety G₂ K X₂ _ v₂).structureMorphism)
    (hψinj : Function.Injective (B.hodgeDomainMap f.tripleMap.pairMap))
    (hE : ∀ (x y : (B.hodgeDomain G₂ X₂).carrier) (g h : G₂.Points RationalFiniteAdeleRing),
      (adelicRelating (B.hodgeDomain G₂ X₂) (P₂.level K₀) x y g h).Finite)
    -- (F)
    (hF : ∀ (K : FiniteAdelicLevel G₂) (hK : (P₁.level K₁).MapsTo K f.tripleMap.pairMap.hom),
      K.IsCompactOpen → K.subgroup ≤ (P₂.level K₀).subgroup →
        Flat (remark3214Hom B.toModelGeometryBoundary f K hK))  :
    ∃ (K₂ : CompactOpenSubgroup Γ₂) (hK : (P₁.level K₁).MapsTo (P₂.level K₂) f.tripleMap.pairMap.hom),
      K₂.toSubgroup.comap L.ϕ = K₁.toSubgroup ∧ K₂.toSubgroup ≤ K₀.toSubgroup ∧
      IsClosedImmersion (remark3214Hom B.toModelGeometryBoundary f (P₂.level K₂) hK) ∧
      IsOpenImmersion (remark3214Hom B.toModelGeometryBoundary f (P₂.level K₂) hK) := by
  obtain ⟨ι, _, _, 𝒦, hmono, hdir, hc, hinf, hle⟩ :=
    exists_primeToPLevelFamily L.ϕ hϕc hind hbasis K₁ K₀ hmaps
  have h𝒦 : ∀ i, (P₁.level K₁).MapsTo (P₂.level (𝒦 i)) f.tripleMap.pairMap.hom := fun i =>
    Subgroup.map_le_iff_le_comap.2 (L.comap_level K₁ _ (hc i)).ge
  obtain ⟨i, hi⟩ := remark3215_generic_of_family B f hφ (P₁.level_isCompactOpen K₁) (P₂.level K₀)
    hK₀H₂ (fun i => P₂.level (𝒦 i)) (fun h => P₂.level_mono (hmono h)) hdir h𝒦
    (fun i => ⟨P₂.level_isCompactOpen _, P₂.level_mono (hle i)⟩) L.ρ L.hι
    (L.comap_iInf K₁ 𝒦 hc) (L.mapAlg_mem_range K₁ 𝒦 hinf) hA hB hC hC' hψinj hE hF
  exact ⟨𝒦 i, h𝒦 i, hc i, hle i, hi⟩

end PrimeToPLevelLink

end VasiuICM.Va3
