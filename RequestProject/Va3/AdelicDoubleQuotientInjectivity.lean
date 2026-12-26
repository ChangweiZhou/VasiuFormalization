import RequestProject.Va3.ShimuraTowerBoundary
import RequestProject.Va3.RationalPointsOfClosedSubgroup
import Mathlib.Tactic.Group

/-!
# Injectivity at infinite level on adelic double quotients ([De1, 1.15], step L6d)

Let `φ : G₁ → G₂` be a closed immersion, `ψ : X₁ → X₂` an injective `φ`-equivariant map of
domains, and `𝒦` a directed family of levels of `G₂`, each containing `φ(H₁)`, with
intersection `φ(H₁)`. If, for one member `K₀` of the family, every set of rational elements
relating two pairs at level `K₀` is finite (proper discontinuity of arithmetic groups, an input),
then two points of `G₁(ℚ)\(X₁ × G₁(𝔸_f)/H₁)` with the same image at every level of `𝒦` are equal.

This is the centre-free form (the finiteness fails when the centre of `G₂` has infinite
arithmetic subgroups; [De1, 1.15.2] then needs Chevalley's theorem for tori).
-/

noncomputable section

namespace VasiuICM

universe v

open AffineGroupHopf IsDedekindDomain

instance rationalFiniteAdeleRing_nontrivial : Nontrivial RationalFiniteAdeleRing := by
  obtain ⟨v⟩ : Nonempty (HeightOneSpectrum ℤ) :=
    ⟨⟨Ideal.span {(2:ℤ)}, (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two,
      by simp⟩⟩
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have := congrArg (fun x : RationalFiniteAdeleRing => (x v : v.adicCompletion ℚ)) h
  exact one_ne_zero this

/-- The rational elements relating `(x, g)` to `(y, h)` at level `K`. -/
def adelicRelating {G : AffineGroupHopf.{0, v} ℚ} (D : RationalHodgeDomain G)
    (K : FiniteAdelicLevel G) (x y : D.carrier) (g h : G.Points RationalFiniteAdeleRing) :
    Set (G.Points ℚ) :=
  {γ | γ • x = y ∧ ∃ k ∈ K.subgroup, h = rationalPointToFiniteAdele G γ * g * k}

theorem adelicRelating_mono {G : AffineGroupHopf.{0, v} ℚ} (D : RationalHodgeDomain G)
    {K K' : FiniteAdelicLevel G} (hle : K.subgroup ≤ K'.subgroup) (x y : D.carrier)
    (g h : G.Points RationalFiniteAdeleRing) :
    adelicRelating D K x y g h ⊆ adelicRelating D K' x y g h := by
  rintro γ ⟨hγ, k, hk, rfl⟩
  exact ⟨hγ, k, hle hk, rfl⟩

/-- **Infinite-level injectivity ([De1, 1.15], L6d, centre-free form).** -/
theorem adelicDoubleQuotientMapOfHom_eq_of_forall
    {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} (D₁ : RationalHodgeDomain G₁)
    (D₂ : RationalHodgeDomain G₂) (φ : AffineGroupHopf.Hom G₁ G₂) (hφ : φ.IsClosedImmersion)
    (ψ : D₁.carrier → D₂.carrier)
    (hψ : ∀ (q : G₁.Points ℚ) (x : D₁.carrier),
      ψ (q • x) = AffineGroupHopf.Hom.pointsMap φ q • ψ x)
    (hψinj : Function.Injective ψ) {H₁ : FiniteAdelicLevel G₁}
    {ι : Type*} [Nonempty ι] (𝒦 : ι → FiniteAdelicLevel G₂) (h𝒦 : ∀ i, H₁.MapsTo (𝒦 i) φ)
    (hdir : Directed (· ≥ ·) (fun i => (𝒦 i).subgroup))
    (hinf : (⨅ i, (𝒦 i).subgroup) =
      H₁.subgroup.map (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) φ))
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
  rw [hinf] at hk
  obtain ⟨k₁, hk₁, hk₁e⟩ := hk
  have hrγ : Points.mapAlg G₂ (Algebra.ofId ℚ RationalFiniteAdeleRing) γ =
      Φ (h * k₁⁻¹ * g⁻¹) := by
    change r₂ γ = _
    rw [map_mul, map_mul, map_inv, map_inv, hk₁e]
    group
  obtain ⟨γ₁, hγ₁⟩ := Hom.IsClosedImmersion.exists_pointsMap_eq_of_mapAlg hφ
    (Algebra.ofId ℚ RationalFiniteAdeleRing) (RingHom.injective _) γ _ hrγ
  have hΦinj : Function.Injective Φ := hφ.pointsMap_injective RationalFiniteAdeleRing
  have hr : r₂ γ = Φ (rationalPointToFiniteAdele G₁ γ₁) := by
    rw [← hγ₁]; rfl
  apply Quotient.sound
  refine ⟨γ₁, ⟨k₁, hk₁⟩, ?_, ?_⟩
  · apply hψinj
    rw [hψ, hγ₁]
    exact hγx.symm
  · apply hΦinj
    change Φ h = Φ (rationalPointToFiniteAdele G₁ γ₁ * g * k₁)
    rw [map_mul, map_mul, ← hr, hk₁e]
    group

end VasiuICM
