import RequestProject.Vasiu.FaithfullyFlatAdjustedAlgHomDescent

/-! The descended adjusted map reduces to the ORIGINAL map into C/I. The
reduced-cover injectivity is derived from faithful flatness and ideal contraction;
no B→C map, reduction identification, or square-zero lifting is assumed. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C S : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra R S] [Algebra C S]
  [IsScalarTower R C S] [Module.FaithfullyFlat C S]

def faithfullyFlatReductionMap (I : Ideal C) :
    C ⧸ I →ₐ[R] S ⧸ I.map (algebraMap C S) :=
  Ideal.quotientMapₐ (I.map (algebraMap C S))
    (IsScalarTower.toAlgHom R C S) Ideal.le_comap_map

theorem faithfullyFlatReductionMap_injective (I : Ideal C) :
    Function.Injective (faithfullyFlatReductionMap R C S I) := by
  change Function.Injective (Ideal.quotientMap (I.map (algebraMap C S))
    (algebraMap C S) (Ideal.le_comap_map : I ≤
      (I.map (algebraMap C S)).comap (algebraMap C S)))
  exact Ideal.quotientMap_injective'
    (f := algebraMap C S) (H := Ideal.le_comap_map)
    (Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) I).le

theorem existsUnique_adjustedAlgHom_descent_reducing (I : Ideal C)
    (φ : B →ₐ[R] C ⧸ I) (f : B →ₐ[R] S)
    (hc : ∀ b, f b ⊗ₜ[C] (1 : S) = 1 ⊗ₜ[C] f b)
    (hr : (Ideal.Quotient.mkₐ R (I.map (algebraMap C S))).comp f =
      (faithfullyFlatReductionMap R C S I).comp φ) :
    ∃! F : B →ₐ[R] C,
      (IsScalarTower.toAlgHom R C S).comp F = f ∧
      (Ideal.Quotient.mkₐ R I).comp F = φ := by
  obtain ⟨F, hF, huniq⟩ := existsUnique_adjustedAlgHom_descent R B C S f hc
  refine ⟨F, ⟨hF, ?_⟩, fun F' hF' => huniq F' hF'.1⟩
  ext b
  apply faithfullyFlatReductionMap_injective R C S I
  change Ideal.Quotient.mk (I.map (algebraMap C S))
      (algebraMap C S (F b)) = faithfullyFlatReductionMap R C S I (φ b)
  have hv : algebraMap C S (F b) = f b :=
    congrArg (fun k : B →ₐ[R] S => k b) hF
  rw [hv]
  exact congrArg (fun k : B →ₐ[R] S ⧸ I.map (algebraMap C S) => k b) hr

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.faithfullyFlatReductionMap_injective
#print axioms VasiuICM.EtaleDeformation.existsUnique_adjustedAlgHom_descent_reducing
