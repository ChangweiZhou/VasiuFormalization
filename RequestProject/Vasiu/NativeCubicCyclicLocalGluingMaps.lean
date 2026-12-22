import RequestProject.Vasiu.NativeCubicCyclicGluedQuotient
import RequestProject.Vasiu.NativeCubicCyclicSourceOpenCover

/-! Opaque scalar-index transport for the two actual quotient charts. The
original source cover is unchanged; its b.val cast is not assumed definitionally
zero or one. Data maps are uniform, not Prop-valued finite-case elimination. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicQuotientChartPair_eq (b : Fin 2) :
    nativeCyclicQuotientChartPair W n hu P Q hn hb b =
      nativeCyclicChartQuotient W n hu P Q hn hb (b.val : ZMod n) := by
  fin_cases b <;> simp [nativeCyclicQuotientChartPair]

def nativeCyclicLocalQuotientProjection (b : Fin 2) :
    (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).toScheme ⟶
      nativeCyclicQuotientChartPair W n hu P Q hn hb b :=
  nativeCyclicChartQuotientProjection W n hu P Q hn hb (b.val : ZMod n) ≫
    eqToHom (nativeCyclicQuotientChartPair_eq W n hu P Q hn hb b).symm

def nativeCyclicLocalGluingMap (b : Fin 2) :
    (nativeCyclicSourceOpenCover W n hu P Q hn hb).X b ⟶
      nativeCyclicGluedQuotient W n hu P Q hn hb :=
  nativeCyclicLocalQuotientProjection W n hu P Q hn hb b ≫
    nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b

theorem nativeCyclicLocalGluingMap_over (b : Fin 2) :
    nativeCyclicLocalGluingMap W n hu P Q hn hb b ≫
      nativeCyclicGluedQuotientStructure W n hu P Q hn hb =
    (nativeCyclicSourceOpenCover W n hu P Q hn hb).f b ≫ structureMorphism W := by
  simp only [nativeCyclicLocalGluingMap, Category.assoc,
    nativeCyclicGluedQuotientInclusion_over]
  fin_cases b
  · simp [nativeCyclicLocalQuotientProjection, nativeCyclicQuotientChartPair,
      nativeCyclicQuotientChartPairStructure, nativeCyclicChartQuotientProjection_over,
      nativeCyclicChartStructure, nativeCyclicSourceOpenCover_f]
    simpa only [Category.comp_id] using!
      (eqToHom_naturality
        (fun c : ZMod n => (nativeCyclicChartOpen W n hu P Q c).ι ≫ structureMorphism W)
        (show ((0 : ℕ) : ZMod n) = 0 from Nat.cast_zero)).symm
  · simp [nativeCyclicLocalQuotientProjection, nativeCyclicQuotientChartPair,
      nativeCyclicQuotientChartPairStructure, nativeCyclicChartQuotientProjection_over,
      nativeCyclicChartStructure, nativeCyclicSourceOpenCover_f]
    change eqToHom (congrArg (fun c : ZMod n =>
        (nativeCyclicChartOpen W n hu P Q c).toScheme)
        (show ((1 : ℕ) : ZMod n) = 1 from Nat.cast_one)) ≫
      nativeCyclicChartQuotientProjection W n hu P Q hn hb 1 ≫
        nativeCyclicChartQuotientStructure W n hu P Q hn hb 1 =
      (nativeCyclicChartOpen W n hu P Q ((1 : ℕ) : ZMod n)).ι ≫ structureMorphism W
    rw [nativeCyclicChartQuotientProjection_over]
    simpa only [Category.comp_id, nativeCyclicChartStructure] using!
      (eqToHom_naturality
        (fun c : ZMod n => (nativeCyclicChartOpen W n hu P Q c).ι ≫ structureMorphism W)
        (show ((1 : ℕ) : ZMod n) = 1 from Nat.cast_one)).symm


end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientChartPair_eq
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicLocalGluingMap_over
