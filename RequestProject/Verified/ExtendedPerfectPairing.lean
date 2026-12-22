import RequestProject.Verified.DirectSummandDuality

/-!
# Extending a perfect pairing from a direct summand

This file formalizes the operator-level `B` and `B*` algebra in the first
paragraph of Proposition `prop:lie-recovery` of
`Vasiu_integral_models_streamlined.tex`.  A supplied perfect equivalence on
`𝔤_R` is extended by zero across a chosen complement.
-/

universe uR uE

/-- **Perfect direct-summand pairing input in Proposition
`prop:lie-recovery`.**  The field `pairingEquiv` represents the source's
supplied perfect Killing-form equivalence on `𝔤_R`; this structure does not
assert that an arbitrary equivalence is intrinsically the Killing form. -/
structure ExtendedPerfectPairingData (R : Type uR) (E : Type uE) [CommRing R]
    [AddCommGroup E] [Module R E] where
  directSummand : DirectSummandData R E
  pairingEquiv : directSummand.summand ≃ₗ[R]
    Module.Dual R directSummand.summand

namespace ExtendedPerfectPairingData

variable {R : Type uR} {E : Type uE} [CommRing R]
  [AddCommGroup E] [Module R E] (P : ExtendedPerfectPairingData R E)

/-- **Operator `B` from Proposition `prop:lie-recovery`.**  Project to `𝔤_R`,
apply the supplied perfect pairing, and extend the resulting functional by zero
on the complement. -/
noncomputable def B : E →ₗ[R] Module.Dual R E :=
  P.directSummand.extendFunctional.comp
    (P.pairingEquiv.toLinearMap.comp P.directSummand.summandProjection)

/-- **Operator `B*` from Proposition `prop:lie-recovery`.**  Restrict an ambient
functional to `𝔤_R`, apply the inverse perfect pairing, and include into `E`. -/
noncomputable def Bstar : Module.Dual R E →ₗ[R] E :=
  P.directSummand.summand.subtype.comp
    (P.pairingEquiv.symm.toLinearMap.comp P.directSummand.restrictFunctional)

/-- **Identity `B* B = π₀` in the first paragraph of Proposition
`prop:lie-recovery`.** -/
theorem Bstar_comp_B :
    P.Bstar.comp P.B = P.directSummand.projector := by
  unfold B Bstar
  ext x
  simp only [LinearMap.comp_apply]
  have h : P.directSummand.restrictFunctional
      (P.directSummand.extendFunctional
        (P.pairingEquiv (P.directSummand.summandProjection x))) =
      P.pairingEquiv (P.directSummand.summandProjection x) := by
    rw [← LinearMap.comp_apply, P.directSummand.restrict_extend]
    rfl
  simp_all
  rfl

/-- **Identity `B B* = π₀^∨` in the first paragraph of Proposition
`prop:lie-recovery`, where `π₀^∨` is extension after restriction. -/
theorem B_comp_Bstar :
    P.B.comp P.Bstar = P.directSummand.dualProjector := by
  unfold B Bstar
  have h1 : P.directSummand.summandProjection.comp P.directSummand.summand.subtype = LinearMap.id := by
    ext x
    simp [DirectSummandData.summandProjection, Submodule.linearProjOfIsCompl_apply_left P.directSummand.isCompl x]
  have h2 : P.pairingEquiv.toLinearMap.comp P.pairingEquiv.symm.toLinearMap = LinearMap.id := by
    ext x y
    show P.pairingEquiv (P.pairingEquiv.symm x) y = x y
    simp
  have goal_eq : (P.directSummand.extendFunctional ∘ₗ P.pairingEquiv.toLinearMap ∘ₗ P.directSummand.summandProjection) ∘ₗ
        P.directSummand.summand.subtype ∘ₗ P.pairingEquiv.symm.toLinearMap ∘ₗ P.directSummand.restrictFunctional =
      P.directSummand.extendFunctional ∘ₗ P.pairingEquiv.toLinearMap ∘ₗ
        (P.directSummand.summandProjection ∘ₗ P.directSummand.summand.subtype) ∘ₗ
        P.pairingEquiv.symm.toLinearMap ∘ₗ P.directSummand.restrictFunctional := by
    rfl
  rw [goal_eq, h1]
  simp only [LinearMap.id_comp]
  have goal_eq2 : P.directSummand.extendFunctional ∘ₗ P.pairingEquiv.toLinearMap ∘ₗ P.pairingEquiv.symm.toLinearMap ∘ₗ P.directSummand.restrictFunctional =
      P.directSummand.extendFunctional ∘ₗ (P.pairingEquiv.toLinearMap ∘ₗ P.pairingEquiv.symm.toLinearMap) ∘ₗ P.directSummand.restrictFunctional := by rfl
  rw [goal_eq2, h2]
  simp only [LinearMap.id_comp]
  rfl

/-- **Literal dual-map form `B B* = π₀.dualMap` of the identity
`B B* = π₀^∨` in the first paragraph of Proposition `prop:lie-recovery`.** -/
theorem B_comp_Bstar_eq_projector_dualMap :
    P.B.comp P.Bstar = P.directSummand.projector.dualMap := by
  rw [P.B_comp_Bstar, P.directSummand.dualProjector_eq_projector_dualMap]

/-- **Formula for `B` on `𝔤_R` in Proposition `prop:lie-recovery`.** -/
@[simp] theorem B_apply_summand (x : P.directSummand.summand) :
    P.B x = P.directSummand.extendFunctional (P.pairingEquiv x) := by
  unfold B
  simp only [LinearMap.comp_apply]
  congr 1
  have h : P.directSummand.projector x = x := P.directSummand.projector_apply_summand x
  simp only [DirectSummandData.projector] at h
  rw [show P.directSummand.summandProjection x = x from Subtype.coe_injective h]
  rfl

/-- **Vanishing of `B` on the complement in Proposition
`prop:lie-recovery`.** -/
@[simp] theorem B_apply_complement (x : P.directSummand.complement) :
    P.B x = 0 := by
  rw [show P.B x = P.directSummand.extendFunctional
    (P.pairingEquiv (P.directSummand.summandProjection x)) by rfl]
  have h : P.directSummand.summandProjection (x : E) = 0 := by
    exact Submodule.linearProjOfIsCompl_apply_right P.directSummand.isCompl x
  rw [h, map_zero, map_zero]

/-- **Formula for `B*` on a functional extended from `𝔤_R*` in Proposition
`prop:lie-recovery`.** -/
@[simp] theorem Bstar_apply_extended (f : Module.Dual R P.directSummand.summand) :
    P.Bstar (P.directSummand.extendFunctional f) = P.pairingEquiv.symm f := by
  unfold Bstar
  simp only [LinearMap.comp_apply]
  rw [show P.directSummand.restrictFunctional (P.directSummand.extendFunctional f) = f by
    rw [← LinearMap.comp_apply, P.directSummand.restrict_extend]
    rfl]
  rfl

/-- **Kernel `ker(B) = C` for the extended perfect pairing in Proposition
`prop:lie-recovery`.** -/
@[simp] theorem ker_B : LinearMap.ker P.B = P.directSummand.complement := by
  ext x
  constructor
  · intro hx
    have hp : P.directSummand.projector x = 0 := by
      rw [← P.Bstar_comp_B]
      simp only [LinearMap.comp_apply]
      rw [LinearMap.mem_ker.mp hx, map_zero]
    exact (P.directSummand.projector_eq_zero_iff x).mp hp
  · intro hx
    rw [LinearMap.mem_ker]
    have hproj : P.directSummand.summandProjection x = 0 :=
      (Submodule.linearProjOfIsCompl_apply_eq_zero_iff P.directSummand.isCompl).2 hx
    simp [B, hproj]

/-- **Image `im(B*) = 𝔤_R` for the inverse extended pairing in Proposition
`prop:lie-recovery`.** -/
@[simp] theorem range_Bstar : LinearMap.range P.Bstar = P.directSummand.summand := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    exact Submodule.coe_mem _
  · intro x hx
    let xs : P.directSummand.summand := ⟨x, hx⟩
    let f : Module.Dual R P.directSummand.summand := P.pairingEquiv xs
    refine ⟨P.directSummand.extendFunctional f, ?_⟩
    simpa [xs, f] using! P.Bstar_apply_extended f

/-- **Perfect restriction of `B` to `𝔤_R` in Proposition
`prop:lie-recovery`.**  It is exactly the supplied perfect pairing equivalence. -/
noncomputable def restricted_B_equiv :
    P.directSummand.summand ≃ₗ[R] Module.Dual R P.directSummand.summand :=
  P.pairingEquiv

/-- **Agreement of the restricted `B` equivalence with the supplied perfect
Killing-pairing input in Proposition `prop:lie-recovery`.** -/
@[simp] theorem restricted_B_equiv_eq : P.restricted_B_equiv = P.pairingEquiv := rfl

end ExtendedPerfectPairingData
