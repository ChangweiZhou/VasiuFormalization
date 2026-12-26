import RequestProject.Bridge.TauCetiDifferentialCoeff
import PaperLib.NumberTheory.ClassFieldHecke.VeluPointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

/-!
# A CM curve reduces to an ordinary curve at a split prime (CM-4e(iii))

Let `W` be an elliptic curve over a field `k` of characteristic `p` with an endomorphism `ψ`,
`ψ² − bψ + c = 0`, `b² − 4c < 0`, and suppose `X² − bX + c` has two distinct roots modulo `p`
(`p` splits in `ℚ(ψ)` and does not divide the conductor of `ℤ[ψ]`). Then `W` is ordinary.

Proof without quaternion algebras: the differential coefficient `δ = diffCoeff ψ` is a root of
`X² − bX + c` in `k`. Let `s` be the integer lift of the other root. `χ = ψ − s` pulls `ω` back to
`(δ − s) ω ≠ 0`, so it is separable; it satisfies `χ² − (b − 2s)χ + (s² − bs + c) = 0`, so its
degree is `s² − bs + c`, which `p` divides. A separable isogeny over the algebraic closure has as
many kernel points as its degree, so `W` has a point of order `p` over `k̄`.
-/

set_option backward.isDefEq.respectTransparency true

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge

variable {k : Type*} [Field k]

/-- The differential coefficient of `n • 1` is `n`. -/
theorem diffCoeff_zsmul_one {W : WeierstrassCurve.Affine k} [W.IsElliptic] (n : ℤ) :
    diffCoeff (n • (1 : Isogeny.Hom W W)) = n := by
  rw [← diffCoeffRingHom_apply, map_zsmul, map_one, zsmul_one]

/-- **A quadratic endomorphism with a separable shifted copy of degree divisible by `p` forces
ordinary reduction.** -/
theorem isOrdinary_of_quadratic_endomorphism {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (W : WeierstrassCurve k) [W.IsElliptic] (ψ : Isogeny.Hom W.toAffine W.toAffine) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c < 0) (hψ : ψ ^ 2 - b • ψ + c • 1 = 0) (r : ℤ)
    (hr : ((r ^ 2 - b * r + c : ℤ) : k) = 0) (hd : ((2 * r - b : ℤ) : k) ≠ 0) :
    W.IsOrdinary p := by
  classical
  set δ := diffCoeff ψ with hδ
  have hδq : δ ^ 2 - b * δ + c = 0 := by
    have := congrArg diffCoeffRingHom hψ
    rw [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, map_zero, zsmul_eq_mul,
      zsmul_eq_mul, mul_one, diffCoeffRingHom_apply] at this
    exact this
  -- choose the integer root `s` different from `δ`
  obtain ⟨s, hs, hsδ⟩ : ∃ s : ℤ, ((s ^ 2 - b * s + c : ℤ) : k) = 0 ∧ δ - s ≠ 0 := by
    have hfac : (δ - r) * (δ - (b - r)) = 0 := by
      have hr' : (r : k) ^ 2 - b * r + c = 0 := by exact_mod_cast hr
      linear_combination hδq - hr'
    rcases mul_eq_zero.1 hfac with h | h
    · refine ⟨b - r, ?_, ?_⟩
      · have : ((b - r) ^ 2 - b * (b - r) + c : ℤ) = r ^ 2 - b * r + c := by ring
        rw [this]; exact hr
      · push_cast
        have : δ = r := sub_eq_zero.1 h
        rw [this]
        intro h0; apply hd; push_cast; linear_combination h0
    · refine ⟨r, hr, ?_⟩
      have : δ = b - r := sub_eq_zero.1 h
      rw [this]
      intro h0; apply hd; push_cast; linear_combination -h0
  set χ : Isogeny.Hom W.toAffine W.toAffine := ψ - s • 1 with hχ
  have hχδ : diffCoeff χ = δ - s := by
    rw [hχ, ← diffCoeffRingHom_apply, map_sub, diffCoeffRingHom_apply, diffCoeffRingHom_apply,
      diffCoeff_zsmul_one]
  have hχ0 : χ ≠ 0 := by
    intro h0
    apply hsδ
    rw [← hχδ, h0, ← diffCoeffRingHom_apply, map_zero]
  obtain ⟨φ, hφ⟩ := (Isogeny.Hom.eq_zero_or_exists_ofIsogeny χ).resolve_left hχ0
  -- `χ` satisfies a quadratic relation, which computes its degree
  have hχq : χ ^ 2 - (b - 2 * s) • χ + (s ^ 2 - b * s + c) • 1 = 0 := by
    have key : ((Polynomial.X - Polynomial.C s) ^ 2 -
        Polynomial.C (b - 2 * s) * (Polynomial.X - Polynomial.C s) +
        Polynomial.C (s ^ 2 - b * s + c) : Polynomial ℤ) =
        Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c := by
      simp only [map_sub, map_mul, map_add, map_pow, map_ofNat]; ring
    have h := congrArg (Polynomial.aeval (R := ℤ) ψ) key
    rw [map_add (Polynomial.aeval (R := ℤ) ψ), map_sub (Polynomial.aeval (R := ℤ) ψ), map_mul (Polynomial.aeval (R := ℤ) ψ),
      map_pow (Polynomial.aeval (R := ℤ) ψ), map_sub (Polynomial.aeval (R := ℤ) ψ), Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C,
      map_add (Polynomial.aeval (R := ℤ) ψ), map_sub (Polynomial.aeval (R := ℤ) ψ), map_mul (Polynomial.aeval (R := ℤ) ψ),
      map_pow (Polynomial.aeval (R := ℤ) ψ), Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C] at h
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
    rw [hχ, h]
    exact hψ
  have hdisc' : (b - 2 * s) ^ 2 - 4 * (s ^ 2 - b * s + c) < 0 := by nlinarith
  obtain ⟨hdeg, -⟩ := VeluPointMap.degree_eq_of_quadratic hdisc' χ hχq
  have hpdeg : p ∣ φ.degree := by
    rw [← Isogeny.Hom.degree_ofIsogeny, ← hφ, hdeg]
    have := (CharP.intCast_eq_zero_iff k p _).1 hs
    exact Int.natAbs_dvd_natAbs.mpr this |>.trans (by simp)
  -- separability
  have hsep : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField := by
    have hpb : φ.pullbackDifferential (invariantDifferential W.toAffine) =
        diffCoeff χ • invariantDifferential W.toAffine := by
      rw [← Isogeny.Hom.pullbackDifferential_ofIsogeny, ← hφ]
      exact pullbackDifferential_eq_diffCoeff_smul χ
    exact (Isogeny.isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul φ hpb).2
      (hχδ ▸ hsδ)
  -- over the algebraic closure the kernel has `deg φ` points, so one of order `p`
  let kb := AlgebraicClosure k
  let φb := φ.map (algebraMap k kb)
  have : Algebra.IsSeparable φb.fieldPullback.fieldRange (W.toAffine.map (algebraMap k kb)).FunctionField :=
    Isogeny.isSeparable_map φ _
  have hcard : Nat.card φb.ker = φ.degree := by
    rw [Isogeny.card_ker_eq_degree, Isogeny.degree_map]
  have hfin : Finite φb.ker := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact (Isogeny.degree_pos φ).ne')
  obtain ⟨P, hP⟩ := exists_prime_addOrderOf_dvd_card' (G := φb.ker) p (by rw [hcard]; exact hpdeg)
  rw [isOrdinary_iff_exists]
  let e := Point.equivBaseChangeSelf (W.toAffine.map (algebraMap k kb))
  have hpP : p • P = 0 := by rw [← hP]; exact addOrderOf_nsmul_eq_zero P
  have hpPv : p • P.val = 0 := by
    have := congrArg Subtype.val hpP; simpa using this
  have hPne : P.val ≠ 0 := by
    intro h0
    have : P = 0 := Subtype.ext h0
    rw [this, addOrderOf_zero] at hP
    exact hp.out.one_lt.ne hP
  have h1 : p • e.symm P.val = 0 := by rw [← map_nsmul, hpPv, map_zero]
  have h2 : e.symm P.val ≠ 0 := by
    intro h0
    apply hPne
    have := congrArg e h0
    rwa [AddEquiv.apply_symm_apply, map_zero] at this
  exact ⟨e.symm P.val, h1, h2⟩

end VasiuICM.TauCetiBridge
