import RequestProject.Vasiu.PrincipalAugmentationTaylorHeterogeneous
import RequestProject.Vasiu.PrincipalAugmentationTaylorDifferential

/-! All original algebraic forms commute with the heterogeneous Taylor map.
The native map of differentials uses the actual two-base scalar square.
This does not identify algebraic differentials of power series with formal
rank-one differentials. -/
noncomputable section
namespace VasiuICM

theorem powerSeries_map_derivative {B K : Type*} [CommRing B] [CommRing K]
    (β : B →+* K) (f : PowerSeries B) :
    PowerSeries.map β ((PowerSeries.derivative (R := B)) f) =
      (PowerSeries.derivative (R := K)) (PowerSeries.map β f) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add, map_one, map_natCast]

variable {B K C S : Type*} [CommRing B] [CommRing K] [CommRing C] [CommRing S]
  [Algebra B K] [Algebra B C] [Algebra K S] [Algebra C S] [Algebra B S]
  [IsScalarTower B K S] [IsScalarTower B C S] [SMulCommClass K C S]

theorem principalAugmentationTaylorDifferential_of_heterogeneousTaylor
    (β : B →+* K) (σ : C →ₐ[B] B) (τ : S →ₐ[K] K)
    {t : C} (ht : t ∈ nonZeroDivisors C)
    (htS : algebraMap C S t ∈ nonZeroDivisors S)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {algebraMap C S t})
    (hT : ∀ c : C, PowerSeries.map β (principalAugmentationTaylor σ ht hI c) =
      principalAugmentationTaylor τ htS hJ (algebraMap C S c)) :
    letI : Algebra C (PowerSeries B) :=
      (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
    letI : Algebra S (PowerSeries K) :=
      (principalAugmentationTaylor τ htS hJ).toRingHom.toAlgebra
    ∀ w : Ω[C⁄B],
      PowerSeries.map β (principalAugmentationTaylorDifferential σ ht hI w) =
        principalAugmentationTaylorDifferential τ htS hJ
          (KaehlerDifferential.map B K C S w) := by
  letI : Algebra C (PowerSeries B) :=
    (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
  letI : Algebra S (PowerSeries K) :=
    (principalAugmentationTaylor τ htS hJ).toRingHom.toAlgebra
  let f : Ω[C⁄B] →+ PowerSeries K :=
    (PowerSeries.map β).toAddMonoidHom.comp
      (principalAugmentationTaylorDifferential σ ht hI).toAddMonoidHom
  let g : Ω[C⁄B] →+ PowerSeries K :=
    (principalAugmentationTaylorDifferential τ htS hJ).toAddMonoidHom.comp
      (KaehlerDifferential.map B K C S).toAddMonoidHom
  have hgen : ∀ c d : C, f (c • KaehlerDifferential.D B C d) =
      g (c • KaehlerDifferential.D B C d) := by
    intro c d
    change PowerSeries.map β
        (principalAugmentationTaylorDifferential σ ht hI (c • KaehlerDifferential.D B C d)) =
      principalAugmentationTaylorDifferential τ htS hJ
        (KaehlerDifferential.map B K C S (c • KaehlerDifferential.D B C d))
    rw [(principalAugmentationTaylorDifferential σ ht hI).map_smul,
      principalAugmentationTaylorDifferential_D,
      (KaehlerDifferential.map B K C S).map_smul, KaehlerDifferential.map_D]
    have hs : c • KaehlerDifferential.D K S (algebraMap C S d) =
        algebraMap C S c • KaehlerDifferential.D K S (algebraMap C S d) :=
      (IsScalarTower.algebraMap_smul S c _).symm
    rw [hs, (principalAugmentationTaylorDifferential τ htS hJ).map_smul,
      principalAugmentationTaylorDifferential_D]
    change PowerSeries.map β
        (principalAugmentationTaylor σ ht hI c *
          (PowerSeries.derivative (R := B)) (principalAugmentationTaylor σ ht hI d)) =
      principalAugmentationTaylor τ htS hJ (algebraMap C S c) *
        (PowerSeries.derivative (R := K)) (principalAugmentationTaylor τ htS hJ (algebraMap C S d))
    rw [map_mul, hT c, powerSeries_map_derivative, hT d]
  intro w
  have hw : w ∈ Submodule.span C (Set.range (KaehlerDifferential.D B C)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hall : ∀ c : C, f (c • w) = g (c • w) := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨d, rfl⟩ := hx
        exact fun c => hgen c d
    | zero =>
        intro c
        simp
    | add x y _ _ hx hy =>
        intro c
        simp only [smul_add, map_add, hx c, hy c]
    | smul a x _ hx =>
        intro c
        simpa only [smul_smul] using! hx (c*a)
  exact (by simpa only [one_smul] using! hall 1 : f w = g w)

theorem principalAugmentationTaylorDifferential_heterogeneous
    (β : B ≃+* K) (hβ : ∀ b : B, algebraMap B K b = β b)
    (σ : C →ₐ[B] B) (τ : S →ₐ[K] K)
    (haug : ∀ c : C, β (σ c) = τ (algebraMap C S c))
    {t : C} (ht : t ∈ nonZeroDivisors C)
    (htS : algebraMap C S t ∈ nonZeroDivisors S)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {algebraMap C S t}) :
    letI : Algebra C (PowerSeries B) :=
      (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
    letI : Algebra S (PowerSeries K) :=
      (principalAugmentationTaylor τ htS hJ).toRingHom.toAlgebra
    ∀ w : Ω[C⁄B],
      PowerSeries.map β.toRingHom (principalAugmentationTaylorDifferential σ ht hI w) =
        principalAugmentationTaylorDifferential τ htS hJ
          (KaehlerDifferential.map B K C S w) := by
  exact principalAugmentationTaylorDifferential_of_heterogeneousTaylor β.toRingHom σ τ
    ht htS hI hJ (principalAugmentationTaylor_heterogeneous β hβ σ τ haug ht htS hI hJ)

end VasiuICM
#print axioms VasiuICM.powerSeries_map_derivative
#print axioms VasiuICM.principalAugmentationTaylorDifferential_heterogeneous

