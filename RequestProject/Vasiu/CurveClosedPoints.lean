import RequestProject.Vasiu.QuasiFiniteDimension
import Mathlib.AlgebraicGeometry.FunctionField

/-! Local affine dimension-one criterion, not a new globaldimension API.
The chart dimension hypothesis is intermediate and must be supplied from actual
SmoothOfRelativeDimension 1 charts in the original curve application. -/
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.RationalExtension

theorem isClosed_singleton_of_nongeneric_of_affine_dimensionLEOne
    (X : Scheme.{u}) [IsIntegral X]
    (hcharts : ∀ y : X, ∃ U : X.Opens, IsAffineOpen U ∧ y ∈ U ∧
      Ring.DimensionLEOne Γ(X, U))
    (x : X) (hx : x ≠ genericPoint X) : IsClosed ({x} : Set X) := by
  apply isClosed_of_closure_subset
  intro y hy
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  obtain ⟨U, hU, hyU, hdim⟩ := hcharts y
  have hxU : x ∈ U := hxy.mem_open U.isOpen hyU
  letI : Nonempty U := ⟨⟨y, hyU⟩⟩
  letI : Ring.DimensionLEOne Γ(X, U) := hdim
  have hgenU : genericPoint X ∈ U := (genericPoint_specializes y).mem_open U.isOpen hyU
  let px := hU.primeIdealOf ⟨x, hxU⟩
  let py := hU.primeIdealOf ⟨y, hyU⟩
  let pg := hU.primeIdealOf ⟨genericPoint X, hgenU⟩
  have hpg : pg.asIdeal = ⊥ := by
    dsimp [pg]
    rw [hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    rfl
  have hpx : px.asIdeal ≠ ⊥ := by
    intro hbot
    have heq : px = pg := PrimeSpectrum.ext (hbot.trans hpg.symm)
    have he := congrArg hU.fromSpec heq
    apply hx
    simpa only [px, pg, hU.fromSpec_primeIdealOf] using! he
  have hs : (⟨x, hxU⟩ : U) ⤳ ⟨y, hyU⟩ :=
    U.isOpenEmbedding'.isInducing.specializes_iff.mp hxy
  have hle : px.asIdeal ≤ py.asIdeal :=
    (PrimeSpectrum.le_iff_specializes px py).mpr (hs.map hU.isoSpec.hom.continuous)
  have hpmax : px.asIdeal.IsMaximal := px.isPrime.isMaximal hpx
  have heq : px = py := PrimeSpectrum.ext (hpmax.eq_of_le py.isPrime.ne_top hle)
  have he := congrArg hU.fromSpec heq
  have hexy : x = y := by
    simpa only [px, py, hU.fromSpec_primeIdealOf] using! he
  exact hexy.symm

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.isClosed_singleton_of_nongeneric_of_affine_dimensionLEOne
