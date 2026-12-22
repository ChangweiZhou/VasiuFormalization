import RequestProject.Vasiu.SelectedFactorAlgebraTrace

/-! Fixed selected-factor augmentation and its actual rank-one multiplication.
Extracted from the checked proof of algebraTrace_of_selectedFactorEquiv;
no finite/free assumption is needed for these identities. -/
noncomputable section
namespace VasiuICM
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

def selectedFactorAugmentation (ε : S)
    (F : (S ⧸ Ideal.span {1-ε}) ≃ₐ[R] R) : S →ₐ[R] R :=
  F.toAlgHom.comp (Ideal.Quotient.mkₐ R (Ideal.span {1-ε}))

theorem selectedFactorAugmentation_mul (ε : S) (hε : IsIdempotentElem ε)
    (F : (S ⧸ Ideal.span {1-ε}) ≃ₐ[R] R) (c : S) :
    ε*c = selectedFactorAugmentation ε F c • ε := by
  let J : Ideal S := Ideal.span {1-ε}
  let σ := selectedFactorAugmentation ε F
  have hq : Ideal.Quotient.mk J c =
      Ideal.Quotient.mk J (algebraMap R S (σ c)) := by
    apply F.injective
    change σ c = F (algebraMap R (S ⧸ J) (σ c))
    rw [F.commutes]
    rfl
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)
  have hz : ε * (c - algebraMap R S (σ c)) = 0 := by
    rw [hd]
    calc
      ε * ((1-ε)*d) = (ε-ε*ε)*d := by ring
      _ = 0 := by rw [hε, sub_self, zero_mul]
  apply sub_eq_zero.mp
  simpa only [mul_sub, Algebra.smul_def, mul_comm] using! hz

theorem selectedFactorAugmentation_idempotent (ε : S)
    (F : (S ⧸ Ideal.span {1-ε}) ≃ₐ[R] R) :
    selectedFactorAugmentation ε F ε = 1 := by
  have hq : Ideal.Quotient.mk (Ideal.span {1-ε}) ε = 1 := by
    apply Ideal.Quotient.eq.mpr
    have h : 1-ε ∈ Ideal.span {1-ε} := Ideal.subset_span (Set.mem_singleton _)
    simpa only [neg_sub] using! (Ideal.span {1-ε}).neg_mem h
  change F (Ideal.Quotient.mk _ ε) = 1
  rw [hq, map_one]

end VasiuICM
#print axioms VasiuICM.selectedFactorAugmentation_mul
#print axioms VasiuICM.selectedFactorAugmentation_idempotent

