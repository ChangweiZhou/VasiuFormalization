import RequestProject.Vasiu.WeierstrassMiddleChartUnit
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Actual cubic-equation receivers. Literal homogeneous-quotient
coordinate instantiation still needs the separate dehomogenization identity. -/
noncomputable section
universe u v
namespace VasiuICM

theorem filteredCubic_chartTwo_coordinate_mem_of_zero_mem
    {R : Type u} {B : Type v} [CommRing R] [CommRing B]
    (ρ : R →+* B) (a1 a2 a3 a4 a6 : R) (u v : B)
    (hz : MvPolynomial.eval₂Hom ρ ![v,u,1]
      (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0)
    (p : PrimeSpectrum B) (hv : v ∈ p.asIdeal) : u ∈ p.asIdeal := by
  let q := Ideal.Quotient.mk p.asIdeal
  have hvq : q v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
  have hh := congrArg q hz
  have hu : q u ^ 3 = 0 := by
    simpa only [filteredWeierstrassCubic,map_sub,map_mul,map_pow,map_one,map_zero,
      MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,hvq,
      zero_pow (by decide : (2 : ℕ) ≠ 0),zero_pow (by decide : (3 : ℕ) ≠ 0),
      one_pow,mul_zero,zero_mul,sub_zero,zero_sub,neg_eq_zero] using hh
  apply p.isPrime.mem_of_pow_mem 3
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [map_pow] using! hu

/-- D(v) is the chart-zero overlap. Any Nakayama neighborhood r≡1 mod(u,v)
together with D(v) covers the whole literal chart-two spectrum. -/
theorem filteredCubic_chartTwo_basicOpen_cover
    {R : Type u} {B : Type v} [CommRing R] [CommRing B]
    (ρ : R →+* B) (a1 a2 a3 a4 a6 : R) (u v r : B)
    (hz : MvPolynomial.eval₂Hom ρ ![v,u,1]
      (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0)
    (hr : r - 1 ∈ Ideal.span ({u,v} : Set B)) :
    PrimeSpectrum.basicOpen v ⊔ PrimeSpectrum.basicOpen r = ⊤ := by
  apply top_unique
  intro p _
  change v ∉ p.asIdeal ∨ r ∉ p.asIdeal
  by_cases hv : v ∈ p.asIdeal
  · right
    intro hrp
    have hu := filteredCubic_chartTwo_coordinate_mem_of_zero_mem ρ a1 a2 a3 a4 a6 u v hz p hv
    have hJ : Ideal.span ({u,v} : Set B) ≤ p.asIdeal := by
      apply Ideal.span_le.mpr
      intro b hb
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact hu
      · exact Set.mem_singleton_iff.mp hb ▸ hv
    have h1 : (1 : B) ∈ p.asIdeal := by
      simpa only [sub_sub_cancel] using! p.asIdeal.sub_mem hrp (hJ hr)
    exact p.isPrime.one_notMem h1
  · exact Or.inl hv

end VasiuICM

#print axioms VasiuICM.filteredCubic_chartTwo_coordinate_mem_of_zero_mem

#print axioms VasiuICM.filteredCubic_chartTwo_basicOpen_cover
