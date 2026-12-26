import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

/-!
# The action of endomorphisms on the invariant differential

Every endomorphism `f` of an elliptic curve `W` over a field `F` pulls the invariant
differential back to a constant multiple `c(f) ω` (TauCeti,
`Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul`). The constant is a ring
homomorphism `End W →+* F` (Silverman III.5.2), injective in characteristic zero.

This is a step of CM-4e (descent of the CM endomorphisms) in the CM main theorem plan.
-/

set_option backward.isDefEq.respectTransparency true

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} [W.IsElliptic]

/-- The constant `c(f)` with `f^*ω = c(f) ω`. -/
noncomputable def diffCoeff (f : Hom W W) : F :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).exists.choose

theorem pullbackDifferential_eq_diffCoeff_smul (f : Hom W W) :
    f.pullbackDifferential (invariantDifferential W) = diffCoeff f • invariantDifferential W :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).exists.choose_spec

theorem diffCoeff_eq_of_pullbackDifferential {f : Hom W W} {c : F}
    (h : f.pullbackDifferential (invariantDifferential W) = c • invariantDifferential W) :
    diffCoeff f = c :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).unique
    (pullbackDifferential_eq_diffCoeff_smul f) h

/-- **The action on the invariant differential is a ring homomorphism** `End W →+* F`. -/
noncomputable def diffCoeffRingHom : Hom W W →+* F where
  toFun := diffCoeff
  map_one' := diffCoeff_eq_of_pullbackDifferential (by
    rw [Hom.one_def, Hom.pullbackDifferential_id, one_smul]; rfl)
  map_mul' f g := diffCoeff_eq_of_pullbackDifferential (by
    rw [Hom.mul_def, Hom.pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_eq_diffCoeff_smul, LinearMap.map_smul,
      pullbackDifferential_eq_diffCoeff_smul, smul_smul, mul_comm])
  map_zero' := diffCoeff_eq_of_pullbackDifferential (by
    rw [Hom.pullbackDifferential_zero, zero_smul]; rfl)
  map_add' f g := diffCoeff_eq_of_pullbackDifferential (by
    rw [Hom.pullbackDifferential_add_invariantDifferential,
      pullbackDifferential_eq_diffCoeff_smul, pullbackDifferential_eq_diffCoeff_smul, add_smul])

theorem diffCoeffRingHom_apply (f : Hom W W) : diffCoeffRingHom f = diffCoeff f := rfl

/-- **In characteristic zero an endomorphism is determined by its action on `ω`.** -/
theorem diffCoeffRingHom_injective [CharZero F] :
    Function.Injective (diffCoeffRingHom (W := W)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  by_contra hne
  rcases Hom.eq_zero_or_exists_ofIsogeny f with h0 | ⟨φ, rfl⟩
  · exact hne h0
  have hc : φ.pullbackDifferential (invariantDifferential W) =
      diffCoeff (Hom.ofIsogeny φ) • invariantDifferential W := by
    rw [← Hom.pullbackDifferential_ofIsogeny]; exact pullbackDifferential_eq_diffCoeff_smul _
  exact Isogeny.ne_zero_of_pullbackDifferential_eq_smul φ hc hf

end VasiuICM.TauCetiBridge
