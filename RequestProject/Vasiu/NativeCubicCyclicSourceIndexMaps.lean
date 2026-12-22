import RequestProject.Vasiu.NativeCubicCyclicLocalGluingMaps
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

def nativeCyclicSourceZeroMap :
    (nativeCyclicSourceOpenCover W n hu P Q hn hb).X (0 : Fin 2) ⟶
      (nativeCyclicChartOpen W n hu P Q 0).toScheme :=
  eqToHom (congrArg (fun c : ZMod n => (nativeCyclicChartOpen W n hu P Q c).toScheme)
    (show ((0 : ℕ) : ZMod n) = 0 from Nat.cast_zero))
def nativeCyclicSourceOneMap :
    (nativeCyclicSourceOpenCover W n hu P Q hn hb).X (1 : Fin 2) ⟶
      (nativeCyclicChartOpen W n hu P Q 1).toScheme :=
  eqToHom (congrArg (fun c : ZMod n => (nativeCyclicChartOpen W n hu P Q c).toScheme)
    (show ((1 : ℕ) : ZMod n) = 1 from Nat.cast_one))

theorem nativeCyclicSourceZeroMap_over :
    nativeCyclicSourceZeroMap W n hu P Q hn hb ≫ (nativeCyclicChartOpen W n hu P Q 0).ι =
    (nativeCyclicSourceOpenCover W n hu P Q hn hb).f (0 : Fin 2) := by
  simpa only [Category.comp_id] using!
    (eqToHom_naturality (fun c : ZMod n => (nativeCyclicChartOpen W n hu P Q c).ι)
      (show ((0 : ℕ) : ZMod n) = 0 from Nat.cast_zero)).symm

theorem nativeCyclicSourceOneMap_over :
    nativeCyclicSourceOneMap W n hu P Q hn hb ≫ (nativeCyclicChartOpen W n hu P Q 1).ι =
    (nativeCyclicSourceOpenCover W n hu P Q hn hb).f (1 : Fin 2) := by
  simpa only [Category.comp_id] using!
    (eqToHom_naturality (fun c : ZMod n => (nativeCyclicChartOpen W n hu P Q c).ι)
      (show ((1 : ℕ) : ZMod n) = 1 from Nat.cast_one)).symm


end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicSourceZeroMap_over
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicSourceOneMap_over
