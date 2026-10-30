import RequestProject.Vasiu.FaithfullyFlatAdjustedAlgHomReduction

/-! Functoriality of the ORIGINAL reduction along a test-algebra map. No map
from B to C, cocycle, faithful-flatness, or square-zero lifting is assumed. -/
noncomputable section
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C S T : Type u)
  [CommRing R] [CommRing B] [CommRing C] [CommRing S] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R S] [Algebra R T]
  [Algebra C S] [Algebra C T] [IsScalarTower R C S] [IsScalarTower R C T]

theorem adjustedAlgHom_reduction_map (I : Ideal C) (φ : B →ₐ[R] C ⧸ I)
    (f : B →ₐ[R] S) (k : S →ₐ[C] T)
    (hr : (Ideal.Quotient.mkₐ R (I.map (algebraMap C S))).comp f =
      (faithfullyFlatReductionMap R C S I).comp φ) :
    (Ideal.Quotient.mkₐ R (I.map (algebraMap C T))).comp
        ((k.restrictScalars R).comp f) =
      (faithfullyFlatReductionMap R C T I).comp φ := by
  have hk : I.map (algebraMap C S) ≤
      (I.map (algebraMap C T)).comap k := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro c hc
    change k (algebraMap C S c) ∈ I.map (algebraMap C T)
    rw [k.commutes]
    exact Ideal.mem_map_of_mem (algebraMap C T) hc
  let qk : S ⧸ I.map (algebraMap C S) →ₐ[R] T ⧸ I.map (algebraMap C T) :=
    Ideal.quotientMapₐ (I.map (algebraMap C T)) (k.restrictScalars R) hk
  have hnat (z : C ⧸ I) :
      qk (faithfullyFlatReductionMap R C S I z) =
        faithfullyFlatReductionMap R C T I z := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk (I.map (algebraMap C T)) (k (algebraMap C S c)) =
      Ideal.Quotient.mk (I.map (algebraMap C T)) (algebraMap C T c)
    rw [k.commutes]
  ext b
  have hb := congrArg (fun h : B →ₐ[R] S ⧸ I.map (algebraMap C S) => h b) hr
  exact (congrArg qk hb).trans (hnat (φ b))

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.adjustedAlgHom_reduction_map
