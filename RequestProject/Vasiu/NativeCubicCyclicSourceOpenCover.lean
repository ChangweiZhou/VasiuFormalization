import RequestProject.Vasiu.NativeCubicCyclicAffineChart
import Mathlib.AlgebraicGeometry.Gluing

/-! Literal two-open source cover for the native cyclic quotient construction.
No new torsion witnesses or translation action are chosen. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

include hn hb in
theorem nativeCyclicChartOpen_iSup :
    (⨆ b : Fin 2, nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)) = ⊤ := by
  letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  obtain ⟨hP, hQ, h0, h1, hcover, hstable⟩ :=
    nativeCubic_cyclic_twoAffineCover W n hn hu P Q hb
  apply top_unique
  rw [← hcover]
  apply sup_le
  · simpa [nativeCyclicChartOpen] using!
      (le_iSup (fun b : Fin 2 => nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)) 0)
  · simpa [nativeCyclicChartOpen] using!
      (le_iSup (fun b : Fin 2 => nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)) 1)

def nativeCyclicSourceOpenCover : (projectiveScheme W).OpenCover :=
  Scheme.openCoverOfIsOpenCover (projectiveScheme W)
    (fun b : Fin 2 => nativeCyclicChartOpen W n hu P Q (b.val : ZMod n))
    (nativeCyclicChartOpen_iSup W n hu P Q hn hb)

@[simp] theorem nativeCyclicSourceOpenCover_X (b : Fin 2) :
    (nativeCyclicSourceOpenCover W n hu P Q hn hb).X b =
      (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).toScheme := rfl

@[simp] theorem nativeCyclicSourceOpenCover_f (b : Fin 2) :
    (nativeCyclicSourceOpenCover W n hu P Q hn hb).f b =
      (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).ι := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicChartOpen_iSup
