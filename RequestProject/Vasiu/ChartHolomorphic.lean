import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

/-!
# Holomorphy on an open affine chart

Let `ψ_τ : R → ℂ` be a family of complex points of `Spec R`, indexed by `τ` in an open set
`O ⊆ ℂ`, such that every `f ∈ R` gives a holomorphic function `τ ↦ ψ_τ(f)` on `O`. For an open
immersion `i : Spec A → Spec R`, the set `D` of `τ` whose point lies in the chart is open, and
every `f ∈ A` is holomorphic on `D`: locally `f = g / h ^ n` on a basic open `D(h)` inside the
chart.
-/

open CategoryTheory AlgebraicGeometry

namespace VasiuICM.ChartHolomorphic

variable {R A : CommRingCat.{0}} (O : Set ℂ) (ψ : ℂ → (R ⟶ CommRingCat.of ℂ))
  (i : Spec A ⟶ Spec R) [IsOpenImmersion i]

theorem spec_point_mem_basicOpen (φ : R ⟶ CommRingCat.of ℂ) (x : Spec (CommRingCat.of ℂ)) (h : R) :
    (Spec.map φ) x ∈ (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ↔ φ.hom h ≠ 0 := by
  change PrimeSpectrum.comap φ.hom x ∈ PrimeSpectrum.basicOpen h ↔ _
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  have hx : x.asIdeal = ⊥ := (Ideal.eq_bot_or_top x.asIdeal).resolve_right x.isPrime.ne_top
  rw [hx, Ideal.mem_bot]

/-- A complex point factors through the chart once its image lies in the chart. -/
theorem exists_factor (φ : R ⟶ CommRingCat.of ℂ)
    (hx : ∀ x, (Spec.map φ) x ∈ Set.range i) :
    ∃ θ : A ⟶ CommRingCat.of ℂ, Spec.map θ ≫ i = Spec.map φ := by
  have H : Set.range (Spec.map φ) ⊆ Set.range i := by rintro _ ⟨x, rfl⟩; exact hx x
  refine ⟨Spec.preimage (IsOpenImmersion.lift i (Spec.map φ) H), ?_⟩
  rw [Spec.map_preimage, IsOpenImmersion.lift_fac]

/-- Every point of the chart lies in a basic open contained in the chart. -/
theorem exists_basicOpen (y : Spec R) (hy : y ∈ Set.range i) :
    ∃ h : R, y ∈ (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ∧
      (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ⊆ Set.range i := by
  have ho : IsOpen (Set.range i) := i.isOpenEmbedding.isOpen_range
  obtain ⟨_, ⟨h, rfl⟩, hyh, hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open hy ho
  exact ⟨h, hyh, hsub⟩

/-- The localisation at a basic open inside the chart factors through the chart. -/
theorem exists_away_factor (h : R)
    (hsub : (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ⊆ Set.range i) :
    ∃ θ : A ⟶ CommRingCat.of (Localization.Away h),
      Spec.map θ ≫ i = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away h))) := by
  have H : Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away h)))) ⊆
      Set.range i := by
    rintro _ ⟨z, rfl⟩
    apply hsub
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away h) h]
    exact ⟨z, rfl⟩
  refine ⟨Spec.preimage (IsOpenImmersion.lift i _ H), ?_⟩
  rw [Spec.map_preimage, IsOpenImmersion.lift_fac]

/-- **Holomorphy on an open chart.** -/
theorem chart_holomorphic (hO : IsOpen O)
    (hψ : ∀ f : R, DifferentiableOn ℂ (fun τ => (ψ τ).hom f) O) :
    let D : Set ℂ := {τ | τ ∈ O ∧ ∃ φ : A ⟶ CommRingCat.of ℂ, Spec.map φ ≫ i = Spec.map (ψ τ)}
    IsOpen D ∧ ∀ f : A, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧
      ∀ τ ∈ O, ∀ φ : A ⟶ CommRingCat.of ℂ, Spec.map φ ≫ i = Spec.map (ψ τ) → φ.hom f = F τ := by
  intro D
  classical
  have hcont : ∀ h : R, ContinuousOn (fun τ => (ψ τ).hom h) O := fun h => (hψ h).continuousOn
  -- every point of `D` has an open neighbourhood `W h` inside `D`
  let W : R → Set ℂ := fun h => {τ | τ ∈ O ∧ (ψ τ).hom h ≠ 0}
  have hWopen : ∀ h, IsOpen (W h) := by
    intro h
    have h2 : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
    have := (hcont h).isOpen_inter_preimage hO h2
    convert this using 1
    ext τ; simp [W]
  have hloc : ∀ τ0 ∈ D, ∃ h : R, τ0 ∈ W h ∧
      (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ⊆ Set.range i := by
    rintro τ0 ⟨hτ0, φ, hφ⟩
    let x : Spec (CommRingCat.of ℂ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
    have hy : (Spec.map (ψ τ0)) x ∈ Set.range i := by
      rw [← hφ]; exact ⟨(Spec.map φ) x, rfl⟩
    obtain ⟨h, hyh, hsub⟩ := exists_basicOpen i _ hy
    exact ⟨h, ⟨hτ0, (spec_point_mem_basicOpen (ψ τ0) x h).mp hyh⟩, hsub⟩
  have hWD : ∀ h : R, (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ⊆ Set.range i →
      W h ⊆ D := by
    rintro h hsub τ ⟨hτ, hne⟩
    refine ⟨hτ, exists_factor i (ψ τ) fun x => hsub ?_⟩
    exact (spec_point_mem_basicOpen (ψ τ) x h).mpr hne
  have hDopen : IsOpen D := by
    rw [isOpen_iff_forall_mem_open]
    intro τ0 hτ0
    obtain ⟨h, hτ, hsub⟩ := hloc τ0 hτ0
    exact ⟨W h, hWD h hsub, hWopen h, hτ⟩
  refine ⟨hDopen, fun f => ?_⟩
  let F : ℂ → ℂ := fun τ => if hτ : τ ∈ D then (hτ.2.choose).hom f else 0
  have huniq : ∀ τ (φ φ' : A ⟶ CommRingCat.of ℂ), Spec.map φ ≫ i = Spec.map (ψ τ) →
      Spec.map φ' ≫ i = Spec.map (ψ τ) → φ = φ' := by
    intro τ φ φ' h1 h2
    exact Spec.map_injective ((cancel_mono i).mp (h1.trans h2.symm))
  have hF : ∀ τ ∈ O, ∀ φ : A ⟶ CommRingCat.of ℂ, Spec.map φ ≫ i = Spec.map (ψ τ) →
      φ.hom f = F τ := by
    intro τ hτ φ hφ
    have hD : τ ∈ D := ⟨hτ, φ, hφ⟩
    simp only [F, dif_pos hD]
    rw [huniq τ φ _ hφ hD.2.choose_spec]
  refine ⟨F, ?_, hF⟩
  intro τ0 hτ0
  obtain ⟨h, hτ, hsub⟩ := hloc τ0 hτ0
  obtain ⟨θ, hθ⟩ := exists_away_factor i h hsub
  obtain ⟨⟨g, s⟩, hgs⟩ := IsLocalization.surj (Submonoid.powers h) (θ.hom f)
  obtain ⟨n, hn⟩ := s.2
  -- on `W h`, `F = ψ(g) / ψ(h)^n`
  have heq : ∀ τ ∈ W h, F τ = (ψ τ).hom g / (ψ τ).hom h ^ n := by
    rintro τ ⟨hτO, hne⟩
    have hu : IsUnit ((ψ τ).hom h) := isUnit_iff_ne_zero.mpr hne
    let lam : Localization.Away h →+* ℂ := IsLocalization.Away.lift h hu
    have hlam : lam.comp (algebraMap R (Localization.Away h)) = (ψ τ).hom :=
      IsLocalization.Away.lift_comp h hu
    let φ : A ⟶ CommRingCat.of ℂ := θ ≫ CommRingCat.ofHom lam
    have hφ : Spec.map φ ≫ i = Spec.map (ψ τ) := by
      simp only [φ, Spec.map_comp, Category.assoc, hθ]
      rw [← Spec.map_comp]
      congr 1
      ext a
      exact RingHom.congr_fun hlam a
    rw [← hF τ hτO φ hφ]
    change lam (θ.hom f) = _
    have h1 := congrArg lam hgs
    rw [map_mul] at h1
    have e1 : lam (algebraMap R (Localization.Away h) (s : R)) = (ψ τ).hom (s : R) :=
      RingHom.congr_fun hlam _
    have e2 : lam (algebraMap R (Localization.Away h) g) = (ψ τ).hom g := RingHom.congr_fun hlam g
    dsimp only at h1
    rw [e1, e2, ← hn, map_pow] at h1
    rw [eq_div_iff (pow_ne_zero _ hne)]
    exact h1
  have hWO : W h ⊆ O := fun _ hx => hx.1
  have hG : DifferentiableOn ℂ (fun τ => (ψ τ).hom g / (ψ τ).hom h ^ n) (W h) :=
    ((hψ g).mono hWO).div (((hψ h).mono hWO).pow n) fun _ hx => pow_ne_zero _ hx.2
  have hFW : DifferentiableOn ℂ F (W h) := DifferentiableOn.congr hG heq
  exact ((hFW.differentiableAt ((hWopen h).mem_nhds hτ)).differentiableWithinAt)

end VasiuICM.ChartHolomorphic
#print axioms VasiuICM.ChartHolomorphic.chart_holomorphic
