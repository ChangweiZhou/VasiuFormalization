import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.Henselian

noncomputable section
namespace VasiuICM
open Polynomial
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- Lift the existing integer polynomial and existing simple residue root; no new polynomial is chosen. -/
theorem wittHenselian_integerRoot (F : ℤ[X]) (hF : F.Monic) (α : k)
    (hr : (F.map (Int.castRingHom k)).eval α = 0)
    (hd : ((F.map (Int.castRingHom k)).derivative).eval α ≠ 0) :
    ∃ a : WittVector p k, (F.map (Int.castRingHom (WittVector p k))).IsRoot a ∧
      WittVector.constantCoeff a = α := by
  let W := WittVector p k
  let I : Ideal W := Ideal.span {(p : W)}
  let f : W[X] := F.map (Int.castRingHom W)
  let a₀ : W := WittVector.teichmuller p α
  have hc : (WittVector.constantCoeff : W →+* k) a₀ = α :=
    WittVector.teichmuller_coeff_zero p α
  have hmap : f.map (WittVector.constantCoeff : W →+* k) = F.map (Int.castRingHom k) := by
    ext n
    simp [f]
  have hdrmap : f.derivative.map (WittVector.constantCoeff : W →+* k) =
      (F.map (Int.castRingHom k)).derivative := by
    rw [← Polynomial.derivative_map, hmap]
  have hz : f.eval a₀ ∈ I := by
    apply (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr
    change WittVector.constantCoeff (f.eval a₀) = 0
    rw [← Polynomial.eval_map_apply, hmap, hc]
    exact hr
  have hdn : WittVector.constantCoeff (f.derivative.eval a₀) ≠ 0 := by
    rw [← Polynomial.eval_map_apply, hdrmap, hc]
    exact hd
  have hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)) := by
    let e : W ⧸ I ≃+* k := WittVector.quotientPEquiv
    have he : IsUnit (e (Ideal.Quotient.mk I (f.derivative.eval a₀))) :=
      isUnit_iff_ne_zero.mpr hdn
    have hb := he.map e.symm.toRingHom
    change IsUnit (e.symm (e (Ideal.Quotient.mk I (f.derivative.eval a₀)))) at hb
    rw [e.symm_apply_apply] at hb
    exact hb
  have hf : f.Monic := hF.map _
  obtain ⟨a, ha, hres⟩ := HenselianRing.is_henselian f hf a₀ hz hu
  refine ⟨a, ha, ?_⟩
  have he : WittVector.constantCoeff (a - a₀) = 0 :=
    (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp hres
  rw [map_sub, sub_eq_zero, hc] at he
  exact he
end VasiuICM
#print axioms VasiuICM.wittHenselian_integerRoot
