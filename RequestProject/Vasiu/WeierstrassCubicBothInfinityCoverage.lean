import RequestProject.Vasiu.WeierstrassCubicBothInfinityChart

/-! # Coverage of the actual Y×Y input chart

The two input Z-nonvanishing loci and the explicit three-stage addition
neighborhood cover the actual Y×Y tensor spectrum. A prime outside the two
Z loci kills both Y-chart U coordinates by the actual cubic equations.
Its quotient map therefore factors through the actual origin pair, which
already factors through the new addition neighborhood. The argument uses
primality of this quotient, never reducedness of the original base.

This file proves coverage only. Agreement and gluing of the addition maps
on these three opens remain separate obligations.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
open scoped TensorProduct Polynomial.Bivariate

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The composite of the three actual localization maps. -/
def bothInfinityToRing : BothInfinityPairRing W →+* BothInfinityRing W :=
  (algebraMap (BothInfinityDRing W) (BothInfinityRing W)).comp
    ((algebraMap (BothInfinityARing W) (BothInfinityDRing W)).comp
      (algebraMap (BothInfinityPairRing W) (BothInfinityARing W)))

@[simp] theorem bothInfinityOriginRingHom_toRing (r : BothInfinityPairRing W) :
    bothInfinityOriginRingHom W (bothInfinityToRing W r) =
      bothInfinityOriginPairRingHom W r := by
  simp only [bothInfinityToRing, RingHom.comp_apply, bothInfinityOriginRingHom_D,
    bothInfinityOriginD_A, bothInfinityOriginA_pair]

/-- The same addition domain, now included in its actual Y×Y input spectrum. -/
def bothInfinityOpenToPair : bothInfinityScheme W ⟶
    Spec (CommRingCat.of (BothInfinityPairRing W)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (BothInfinityDRing W) (BothInfinityRing W))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (BothInfinityARing W) (BothInfinityDRing W))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (BothInfinityPairRing W) (BothInfinityARing W)))

instance bothInfinityOpenToPair_isOpenImmersion :
    IsOpenImmersion (bothInfinityOpenToPair W) := by
  dsimp only [bothInfinityOpenToPair]
  infer_instance

theorem bothInfinityOpenToPair_eq :
    bothInfinityOpenToPair W = Spec.map (CommRingCat.ofHom (bothInfinityToRing W)) := by
  simp only [bothInfinityOpenToPair, ← Spec.map_comp]
  rfl

@[reassoc] theorem bothInfinityOpenToPair_inclusion :
    bothInfinityOpenToPair W ≫ bothInfinityPairOpenInclusion W = bothInfinityOpenInclusion W := by
  simp only [bothInfinityOpenToPair, bothInfinityOpenInclusion, Category.assoc]

/-- Any map annihilating all four genuine input coordinates factors through
actual evaluation at the origin pair. No equality of maps is assumed. -/
theorem bothInfinityOriginPairRingHom_universal {K : Type*} [CommRing K]
    (f : BothInfinityPairRing W →+* K)
    (hu : f (bothInfinityInput W 0) = 0) (hv : f (bothInfinityInput W 1) = 0)
    (hs : f (bothInfinityInput W 2) = 0) (ht : f (bothInfinityInput W 3) = 0) :
    f = (f.comp (algebraMap A (BothInfinityPairRing W))).comp
      (bothInfinityOriginPairRingHom W) := by
  apply Algebra.TensorProduct.ringHom_ext
    (R := A) (A := YAffineRing W) (B := YAffineRing W) (C := K)
  · change f.comp (bothInfinityPairLeft W) =
      ((f.comp (algebraMap A (BothInfinityPairRing W))).comp
        (bothInfinityOriginPairRingHom W)).comp (bothInfinityPairLeft W)
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change f (bothInfinityPairLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
          f (algebraMap A (BothInfinityPairRing W)
            (bothInfinityOriginPairRingHom W
              (bothInfinityPairLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))))
        rw [bothInfinityPairLeft_base, bothInfinityOriginPairRingHom_base]
      · change f (bothInfinityInput W 0) =
          f (algebraMap A (BothInfinityPairRing W)
            (bothInfinityOriginPairRingHom W (bothInfinityInput W 0)))
        rw [hu, bothInfinityOriginPairRingHom_input, RingHom.map_zero, RingHom.map_zero]
    · change f (bothInfinityInput W 1) =
        f (algebraMap A (BothInfinityPairRing W)
          (bothInfinityOriginPairRingHom W (bothInfinityInput W 1)))
      rw [hv, bothInfinityOriginPairRingHom_input, RingHom.map_zero, RingHom.map_zero]
  · change f.comp (bothInfinityPairRight W) =
      ((f.comp (algebraMap A (BothInfinityPairRing W))).comp
        (bothInfinityOriginPairRingHom W)).comp (bothInfinityPairRight W)
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change f (bothInfinityPairRight W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
          f (algebraMap A (BothInfinityPairRing W)
            (bothInfinityOriginPairRingHom W
              (bothInfinityPairRight W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))))
        rw [bothInfinityPairRight_base, bothInfinityOriginPairRingHom_base]
      · change f (bothInfinityInput W 2) =
          f (algebraMap A (BothInfinityPairRing W)
            (bothInfinityOriginPairRingHom W (bothInfinityInput W 2)))
        rw [hs, bothInfinityOriginPairRingHom_input, RingHom.map_zero, RingHom.map_zero]
    · change f (bothInfinityInput W 3) =
        f (algebraMap A (BothInfinityPairRing W)
          (bothInfinityOriginPairRingHom W (bothInfinityInput W 3)))
      rw [ht, bothInfinityOriginPairRingHom_input, RingHom.map_zero, RingHom.map_zero]

private theorem yCoordinateRing_map_U_zero_of_V_zero {K : Type*} [CommRing K] [IsDomain K]
    (f : YAffineRing W →+* K) (hv : f (affineV W) = 0) : f (affineU W) = 0 := by
  have h := (WeierstrassCurve.Projective.equation_iff _).mp
    (yCoordinateRing_equation_map W (K := K) f)
  have hu : f (affineU W) ^ 3 = 0 := by
    simpa only [WeierstrassCurve.Projective.fin3_def_ext, hv, one_pow, one_mul, mul_one,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_mul, mul_zero,
      zero_add, add_zero, zero_sub, neg_eq_zero] using h
  exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hu

/-- Every prime where both input Z coordinates vanish is reached from the
actual addition neighborhood, through the actual origin factorization. -/
theorem bothInfinityPrime_lift_of_inputs_at_infinity
    (x : PrimeSpectrum (BothInfinityPairRing W))
    (hv : bothInfinityInput W 1 ∈ x.asIdeal)
    (ht : bothInfinityInput W 3 ∈ x.asIdeal) :
    ∃ y : PrimeSpectrum (BothInfinityRing W), PrimeSpectrum.comap (bothInfinityToRing W) y = x := by
  letI : x.asIdeal.IsPrime := x.isPrime
  let K := BothInfinityPairRing W ⧸ x.asIdeal
  let q : BothInfinityPairRing W →+* K := Ideal.Quotient.mk x.asIdeal
  have hv' : q (bothInfinityInput W 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
  have ht' : q (bothInfinityInput W 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have hu' : q (bothInfinityInput W 0) = 0 :=
    yCoordinateRing_map_U_zero_of_V_zero W (K := K) (q.comp (bothInfinityPairLeft W)) hv'
  have hs' : q (bothInfinityInput W 2) = 0 :=
    yCoordinateRing_map_U_zero_of_V_zero W (K := K) (q.comp (bothInfinityPairRight W)) ht'
  have hq := bothInfinityOriginPairRingHom_universal W (K := K) q hu' hv' hs' ht'
  let q' : BothInfinityRing W →+* K :=
    (q.comp (algebraMap A (BothInfinityPairRing W))).comp (bothInfinityOriginRingHom W)
  have hcomp : q'.comp (bothInfinityToRing W) = q := by
    ext r
    change q (algebraMap A (BothInfinityPairRing W)
      (bothInfinityOriginRingHom W (bothInfinityToRing W r))) = q r
    rw [bothInfinityOriginRingHom_toRing]
    exact (RingHom.congr_fun hq r).symm
  let p : PrimeSpectrum K := ⟨⊥, inferInstance⟩
  refine ⟨PrimeSpectrum.comap q' p, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, hcomp]
  apply PrimeSpectrum.ext
  ext r
  change q r ∈ (⊥ : Ideal K) ↔ r ∈ x.asIdeal
  rw [Ideal.mem_bot]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- A pointwise form of the three-open cover in the actual tensor spectrum. -/
theorem bothInfinityPair_three_cases (x : PrimeSpectrum (BothInfinityPairRing W)) :
    x ∈ PrimeSpectrum.basicOpen (bothInfinityInput W 1) ∨
      x ∈ PrimeSpectrum.basicOpen (bothInfinityInput W 3) ∨
        x ∈ Set.range (PrimeSpectrum.comap (bothInfinityToRing W)) := by
  classical
  by_cases hv : bothInfinityInput W 1 ∈ x.asIdeal
  · by_cases ht : bothInfinityInput W 3 ∈ x.asIdeal
    · exact Or.inr (Or.inr (bothInfinityPrime_lift_of_inputs_at_infinity W x hv ht))
    · exact Or.inr (Or.inl ((PrimeSpectrum.mem_basicOpen _ _).mpr ht))
  · exact Or.inl ((PrimeSpectrum.mem_basicOpen _ _).mpr hv)

/-- The two ordinary-input loci and the new (O,O) neighborhood cover Y×Y. -/
theorem bothInfinityPairCover_sup_eq_top :
    PrimeSpectrum.basicOpen (bothInfinityInput W 1) ⊔
      (PrimeSpectrum.basicOpen (bothInfinityInput W 3) ⊔
        (bothInfinityOpenToPair W).opensRange) = ⊤ := by
  apply top_le_iff.mp
  intro x hx
  rcases bothInfinityPair_three_cases W x with hv | ht | hnew
  · exact Or.inl hv
  · exact Or.inr (Or.inl ht)
  · apply Or.inr ∘ Or.inr
    obtain ⟨y, hy⟩ := hnew
    apply Scheme.Hom.mem_opensRange.mpr
    refine ⟨y, ?_⟩
    rw [bothInfinityOpenToPair_eq]
    exact hy

/-- The three actual covering opens, with the new addition domain last. -/
def bothInfinityPairCoverOpen : Fin 3 → (Spec (CommRingCat.of (BothInfinityPairRing W))).Opens :=
  ![PrimeSpectrum.basicOpen (bothInfinityInput W 1),
    PrimeSpectrum.basicOpen (bothInfinityInput W 3), (bothInfinityOpenToPair W).opensRange]

theorem bothInfinityPairCoverOpen_iSup_eq_top :
    (⨆ i, bothInfinityPairCoverOpen W i) = ⊤ := by
  apply top_le_iff.mp
  intro x hx
  have hx' : x ∈ PrimeSpectrum.basicOpen (bothInfinityInput W 1) ⊔
      (PrimeSpectrum.basicOpen (bothInfinityInput W 3) ⊔
        (bothInfinityOpenToPair W).opensRange) := by
    rw [bothInfinityPairCover_sup_eq_top]
    trivial
  rcases hx' with hv | ht | hnew
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨0, hv⟩
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨1, ht⟩
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨2, hnew⟩

/-- A genuine scheme open cover of the original Y×Y tensor spectrum. -/
def bothInfinityPairOpenCover :
    (Spec (CommRingCat.of (BothInfinityPairRing W))).OpenCover :=
  Scheme.openCoverOfIsOpenCover (Spec (CommRingCat.of (BothInfinityPairRing W)))
    (bothInfinityPairCoverOpen W) (.mk (bothInfinityPairCoverOpen_iSup_eq_top W))

end VasiuICM.WeierstrassCubic
