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

end PrimeToPLevelLink

end VasiuICM.Va3
