import RequestProject.Crystalline.IntrinsicDrinfeldKernelComponents

/-! Exact lower-index embedding and literal scaled-generator section readbacks.
These are inputs to the actual lower torsion coproduct splitting, not an
assumption of a separate lower basis. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.DrinfeldIndex
variable {m n : ℕ} [NeZero m] [NeZero n]
def lowerPairIndex (i : Fin (m*m)) : Fin (n*n) :=
  pairEquiv (lower (n := n) (pairEquiv.symm i).1, lower (n := n) (pairEquiv.symm i).2)

 theorem lowerPairIndex_injective (hmn : m ∣ n) :
    Function.Injective (lowerPairIndex (m := m) (n := n)) := by
  intro i j hij
  apply (pairEquiv (n := m)).symm.injective
  have hh := (pairEquiv (n := n)).injective hij
  exact Prod.ext (lower_injective hmn (congrArg Prod.fst hh))
    (lower_injective hmn (congrArg Prod.snd hh))

 theorem exists_lowerPairIndex_of_annihilated (hmn : m ∣ n)
    (v : ZMod n × ZMod n) (hv : m • v = 0) :
    ∃ i : Fin (m*m), lowerPairIndex (m := m) (n := n) i = pairEquiv v := by
  have h1 : (m : ZMod n) * v.1 = 0 := by
    have hh := congrArg Prod.fst hv
    change m • v.1 = 0 at hh
    simpa only [nsmul_eq_mul] using! hh
  have h2 : (m : ZMod n) * v.2 = 0 := by
    have hh := congrArg Prod.snd hv
    change m • v.2 = 0 at hh
    simpa only [nsmul_eq_mul] using! hh
  obtain ⟨a, ha, _⟩ := (mul_eq_zero_iff_exists_lower hmn v.1).mp h1
  obtain ⟨b, hb, _⟩ := (mul_eq_zero_iff_exists_lower hmn v.2).mp h2
  refine ⟨pairEquiv (a,b), ?_⟩
  simp [lowerPairIndex, ha, hb]
end VasiuICM.DrinfeldIndex

namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

 theorem lowerBasisTuple_eq_upper {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m ∣ n) (P Q : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1) (i : Fin (m*m)) :
    G.toAnthropicRelativeGroupLaw.basisTupleOver m t
        (G.toAnthropicRelativeGroupLaw.nsmul t (n/m) P)
        (G.toAnthropicRelativeGroupLaw.nsmul t (n/m) Q) i =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
        (DrinfeldIndex.lowerPairIndex (n := n) i) := by
  let z := (DrinfeldIndex.pairEquiv (n := m)).symm i
  have hz : DrinfeldIndex.pairEquiv z = i := Equiv.apply_symm_apply _ i
  have hh := G.drinfeldIndexHom_lower_left t hmn P Q hP hQ z
  rw [G.drinfeldIndexHom_left] at hh
  rw [← hz]
  simpa only [DrinfeldIndex.lowerPairIndex, Equiv.symm_apply_apply,
    RelativeGroupLaw.basisTupleOver, DrinfeldIndex.pairEquiv_val_div,
    DrinfeldIndex.pairEquiv_val_mod] using hh.symm

 theorem lowerGenerators_torsion {m n : ℕ} (hmn : m ∣ n)
    (P : SchemeHomOver t G.hom) (hP : (schemeHomOverToOverHom P)^n = 1) :
    (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t (n/m) P))^m = 1 := by
  rw [G.toAnthropicRelativeGroupLaw_nsmul, ← pow_mul,
    Nat.mul_comm (n/m) m, Nat.mul_div_cancel' hmn, hP]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.DrinfeldIndex.exists_lowerPairIndex_of_annihilated
#print axioms VasiuICM.CommGroupSchemeOver.lowerBasisTuple_eq_upper
#print axioms VasiuICM.CommGroupSchemeOver.lowerGenerators_torsion
