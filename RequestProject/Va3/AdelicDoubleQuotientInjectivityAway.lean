import RequestProject.Va3.AdelicDoubleQuotientInjectivity

/-!
# Infinite-level injectivity for families of levels with a fixed `p`-part ([De1, 1.15], L6d)

A variant of `adelicDoubleQuotientMapOfHom_eq_of_forall` for the prime-to-`p` levels `H_{2,p} × K₂`
of the full model: their intersection is `H_{2,p} × φ(K₁)`, not `φ(H₁)`, so the hypothesis on the
intersection is weakened to `φ⁻¹(⨅ 𝒦) = H₁` and a condition after restriction away from `p`.
-/

noncomputable section

namespace VasiuICM

open AffineGroupHopf

/-- **Infinite-level injectivity, with the intersection of the levels only controlled through `φ⁻¹`
and a quotient of the adeles** (for families of levels with a fixed `p`-part). The hypothesis
`⨅ 𝒦 = φ(H₁)` of `adelicDoubleQuotientMapOfHom_eq_of_forall` is replaced by: (h1) `φ⁻¹(⨅ 𝒦) = H₁`, and
(h2) the image of `⨅ 𝒦` under `ρ : 𝔸_f → A'` lies in `φ(G₁(A'))`, for an `A'` (such as `𝔸_f^p`) into
which `ℚ` embeds. -/
theorem adelicDoubleQuotientMapOfHom_eq_of_forall_away
    {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} (D₁ : RationalHodgeDomain G₁)
    (D₂ : RationalHodgeDomain G₂) (φ : AffineGroupHopf.Hom G₁ G₂) (hφ : φ.IsClosedImmersion)
    (ψ : D₁.carrier → D₂.carrier)
    (hψ : ∀ (q : G₁.Points ℚ) (x : D₁.carrier),
      ψ (q • x) = AffineGroupHopf.Hom.pointsMap φ q • ψ x)
    (hψinj : Function.Injective ψ) {H₁ : FiniteAdelicLevel G₁}
    {ι : Type*} [Nonempty ι] (𝒦 : ι → FiniteAdelicLevel G₂) (h𝒦 : ∀ i, H₁.MapsTo (𝒦 i) φ)
    (hdir : Directed (· ≥ ·) (fun i => (𝒦 i).subgroup))
    {A' : Type} [CommRing A'] [Algebra ℚ A'] (ρ : RationalFiniteAdeleRing →ₐ[ℚ] A')
    (hι : Function.Injective (ρ.comp (Algebra.ofId ℚ RationalFiniteAdeleRing)))
    (h1 : (⨅ i, (𝒦 i).subgroup).comap
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) φ) = H₁.subgroup)
    (h2 : ∀ k ∈ (⨅ i, (𝒦 i).subgroup), AffineGroupHopf.Points.mapAlg G₂ ρ k ∈
      Set.range (AffineGroupHopf.Hom.pointsMap (A := A') φ))
    (i₀ : ι) (hfin : ∀ (x y : D₂.carrier) (g h : G₂.Points RationalFiniteAdeleRing),
      (adelicRelating D₂ (𝒦 i₀) x y g h).Finite)
    (a b : AdelicDoubleQuotient G₁ D₁ H₁)
    (hab : ∀ i, adelicDoubleQuotientMapOfHom D₁ D₂ φ ψ hψ (h𝒦 i) a =
      adelicDoubleQuotientMapOfHom D₁ D₂ φ ψ hψ (h𝒦 i) b) : a = b := by
  classical
  induction a using Quotient.inductionOn with | h a => ?_
  induction b using Quotient.inductionOn with | h b => ?_
  obtain ⟨x, g⟩ := a
  obtain ⟨y, h⟩ := b
  set Φ := AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) φ
  set R : ι → Set (G₂.Points ℚ) := fun i => adelicRelating D₂ (𝒦 i) (ψ x) (ψ y) (Φ g) (Φ h)
  have hall : ∀ i, (R i).Nonempty := by
    intro i
    have := Quotient.exact (hab i)
    obtain ⟨γ, k, hD, hA⟩ := this
    exact ⟨γ, hD.symm, k.1, k.2, hA⟩
  have hRmono : ∀ {i j}, (𝒦 i).subgroup ≤ (𝒦 j).subgroup → R i ⊆ R j :=
    fun hle => adelicRelating_mono D₂ hle _ _ _ _
  set F := (hfin (ψ x) (ψ y) (Φ g) (Φ h)).toFinset
  have key : ∃ γ, ∀ i, γ ∈ R i := by
    by_contra hno
    push Not at hno
    have : ∀ γ ∈ F, ∃ i, γ ∉ R i := fun γ _ => hno γ
    choose! j hj using this
    obtain ⟨m, hm⟩ : ∃ m, (𝒦 m).subgroup ≤ (𝒦 i₀).subgroup ∧
        ∀ γ ∈ F, (𝒦 m).subgroup ≤ (𝒦 (j γ)).subgroup := by
      induction F using Finset.induction_on with
      | empty => exact ⟨i₀, le_rfl, by simp⟩
      | insert a s ha ih =>
        obtain ⟨m, hm₀, hms⟩ := ih
        obtain ⟨m', hm'1, hm'2⟩ := hdir m (j a)
        refine ⟨m', hm'1.trans hm₀, ?_⟩
        intro γ hγ
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact hm'2
        · exact hm'1.trans (hms γ hγ)
    obtain ⟨γ, hγ⟩ := hall m
    have hγF : γ ∈ F := by
      rw [Set.Finite.mem_toFinset]; exact hRmono hm.1 hγ
    exact hj γ hγF (hRmono (hm.2 γ hγF) hγ)
  obtain ⟨γ, hγ⟩ := key
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨hγx, -⟩ := hγ i
  set r₂ := rationalPointToFiniteAdele G₂
  have hk : (r₂ γ * Φ g)⁻¹ * Φ h ∈ ⨅ i, (𝒦 i).subgroup := by
    rw [Subgroup.mem_iInf]
    intro i
    obtain ⟨-, k, hk, hkh⟩ := hγ i
    have e : Φ h = r₂ γ * Φ g * k := hkh
    rw [e, inv_mul_cancel_left]; exact hk
  set k := (r₂ γ * Φ g)⁻¹ * Φ h with hkdef
  obtain ⟨u, hu⟩ := h2 k hk
  have hrk : r₂ γ = Φ h * k⁻¹ * (Φ g)⁻¹ := by rw [hkdef]; group
  have hrγ : Points.mapAlg G₂ (ρ.comp (Algebra.ofId ℚ RationalFiniteAdeleRing)) γ =
      Hom.pointsMap φ (Points.mapAlg G₁ ρ h * u⁻¹ * (Points.mapAlg G₁ ρ g)⁻¹) := by
    rw [Points.mapAlg_comp]
    change Points.mapAlg G₂ ρ (r₂ γ) = _
    rw [hrk, map_mul, map_mul, map_inv, map_inv, ← hu, map_mul, map_mul, map_inv, map_inv]
    rfl
  obtain ⟨γ₁, hγ₁⟩ := Hom.IsClosedImmersion.exists_pointsMap_eq_of_mapAlg hφ
    (ρ.comp (Algebra.ofId ℚ RationalFiniteAdeleRing)) hι γ _ hrγ
  have hr : r₂ γ = Φ (rationalPointToFiniteAdele G₁ γ₁) := by
    rw [← hγ₁]; rfl
  have hk₁ : (rationalPointToFiniteAdele G₁ γ₁ * g)⁻¹ * h ∈ H₁.subgroup := by
    rw [← h1, Subgroup.mem_comap]
    have : Φ ((rationalPointToFiniteAdele G₁ γ₁ * g)⁻¹ * h) = k := by
      rw [hkdef, hr, map_mul, map_inv, map_mul]
    rw [this]; exact hk
  apply Quotient.sound
  refine ⟨γ₁, ⟨_, hk₁⟩, ?_, ?_⟩
  · apply hψinj
    rw [hψ, hγ₁]
    exact hγx.symm
  · change h = rationalPointToFiniteAdele G₁ γ₁ * g * ((rationalPointToFiniteAdele G₁ γ₁ * g)⁻¹ * h)
    group

end VasiuICM
