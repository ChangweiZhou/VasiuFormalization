import RequestProject.Vasiu.ResidueExtensionReadback

/-! Compatibility with the given residue-field extension, using the native
residue-field map of the actual local homomorphism. -/
noncomputable section
universe u v
namespace VasiuICM
variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {L : Type v} [Field L] [Algebra R L]
  [Algebra (IsLocalRing.ResidueField R) L]
  [IsScalarTower R (IsLocalRing.ResidueField R) L]
variable {n : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] L) (hf : Function.Surjective f)
local instance residueExtension_fieldMap_kernel_prime :
    (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime f.toRingHom
local instance residueExtension_fieldMap_local :
    IsLocalHom (algebraMap R (residueExtensionStage f)) :=
  residueExtensionStage_isLocalHom f

theorem residueExtensionStage_residueEquiv_fieldMap
    (x : IsLocalRing.ResidueField R) :
    residueExtensionStage_residueEquiv f hf
      (IsLocalRing.ResidueField.map (algebraMap R (residueExtensionStage f)) x) =
        algebraMap (IsLocalRing.ResidueField R) L x := by
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  rw [IsLocalRing.ResidueField.map_residue,
    residueExtensionStage_residueEquiv_scalar]
  exact IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R) L r

theorem residueExtensionStage_residueEquiv_comp_fieldMap :
    (residueExtensionStage_residueEquiv f hf).toRingHom.comp
      (IsLocalRing.ResidueField.map (algebraMap R (residueExtensionStage f))) =
        algebraMap (IsLocalRing.ResidueField R) L := by
  ext x
  exact residueExtensionStage_residueEquiv_fieldMap f hf x
end VasiuICM
#print axioms VasiuICM.residueExtensionStage_residueEquiv_fieldMap
#print axioms VasiuICM.residueExtensionStage_residueEquiv_comp_fieldMap
