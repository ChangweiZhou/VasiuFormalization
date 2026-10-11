import RequestProject.Vasiu.IdealPrincipalPartsAnnihilator

/-! # Actual ideal sections annihilate principal parts on every open -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

theorem principalParts_ideal_section_smul_eq_zero
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(X, U.1), I.ideal U = Ideal.span {t})
    (U : X.Opens) (a : Γ(I.toModules, U))
    (z : Γ(cokernel I.unitToDualModules, U)) :
    HSMul.hSMul (α := Γ(X, U)) (β := Γ(cokernel I.unitToDualModules, U))
      (Scheme.Modules.Hom.app I.toModulesι U a) z = 0 := by
  apply TopCat.Presheaf.IsSheaf.section_ext
    (Scheme.Modules.isSheaf (cokernel I.unitToDualModules))
  intro x hx
  obtain ⟨W, hxW, t, ht, hIW⟩ := hI x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hsub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ U ⊓ W.1 from ⟨hx, hxW⟩) (U ⊓ W.1).isOpen
  have hVU : V ≤ U := le_trans hsub inf_le_left
  have hVW : V ≤ W.1 := le_trans hsub inf_le_right
  let V' : X.affineOpens := ⟨V, hV⟩
  let ρ := (X.presheaf.map (homOfLE hVW).op).hom
  have htV : ρ t ∈ nonZeroDivisors Γ(X, V) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors W V' hVW ht
  have hIV : I.ideal V' = Ideal.span {ρ t} := by
    rw [← I.map_ideal (U := V') (V := W) hVW, hIW,
      Ideal.map_span, Set.image_singleton]
    rfl
  let aV := I.toModules.presheaf.map (homOfLE hVU).op a
  have haV : Scheme.Modules.Hom.app I.toModulesι V aV ∈ I.ideal V' := by
    rw [← I.toModulesSectionsEquiv_coe V' aV]
    exact (I.toModulesSectionsEquiv V' aV).property
  have hz := I.principalParts_smul_eq_zero_of_regular_equation V' htV hIV
    (Scheme.Modules.Hom.app I.toModulesι V aV) haV
    ((Scheme.Modules.presheaf (cokernel I.unitToDualModules)).map (homOfLE hVU).op z)
  refine ⟨V, hVU, hxV, ?_⟩
  rw [map_zero]
  refine (Scheme.Modules.map_smul (cokernel I.unitToDualModules)
    (homOfLE hVU) (Scheme.Modules.Hom.app I.toModulesι U a) z).trans ?_
  rw [← I.toModulesι_app_restrict hVU a]
  exact hz

end AlgebraicGeometry.Scheme.IdealSheafData

#print axioms AlgebraicGeometry.Scheme.IdealSheafData.principalParts_ideal_section_smul_eq_zero
