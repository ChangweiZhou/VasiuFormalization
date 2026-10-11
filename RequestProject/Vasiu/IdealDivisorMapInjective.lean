import RequestProject.Vasiu.FrameRegularMapInjective
import RequestProject.Vasiu.ModuleFramePrincipalParts
import RequestProject.Vasiu.IdealDivisorModuleMap
import RequestProject.Vasiu.IdealSheafModuleFrames

/-! # Injectivity of the actual effective-divisor map

Regular local equations give injectivity on affine neighborhoods. Sheaf
separatedness then proves injectivity on every open and monicity of the
actual canonical map from the structure sheaf into the ideal dual.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- A regular equation proves injectivity of the actual evaluated map. -/
theorem unitToDualModules_affine_injective (U : X.affineOpens)
    {t : Γ(X, U.1)} (ht : t ∈ nonZeroDivisors Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {t}) :
    Function.Injective (Scheme.Modules.Hom.app I.unitToDualModules U.1) := by
  let ξ := I.regularEquationSection U t hI
  have hξ : Scheme.Modules.IsFrameOn ξ U.1 :=
    I.isFrameOn_regularEquationSection U ht hI
  let η := Scheme.Modules.dualFrame ξ hξ
  have hη : Scheme.Modules.IsFrameOn η U.1 := Scheme.Modules.isFrameOn_dualFrame ξ hξ
  have hcan : Scheme.Modules.Hom.app I.unitToDualModules U.1 (1 : Γ(X, U.1)) =
      HSMul.hSMul (α := Γ(X, U.1))
        (β := Γ(Scheme.Modules.dual I.toModules, U.1)) t η := by
    rw [I.unitToDualModules_app_one_dualFrame ξ hξ]
    rw [I.toModulesι_regularEquationSection U t hI]
  exact VasiuICM.frameMap_injective_of_regular (Scheme.Modules.frameSelfEquiv η hη)
    (Scheme.Modules.unitMapOnSections I.unitToDualModules U.1) t ht hcan

/-- Local regular equations yield injectivity on every actual section ring. -/
theorem unitToDualModules_app_injective_of_locally_regular
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(X, U.1), I.ideal U = Ideal.span {t})
    (U : X.Opens) :
    Function.Injective (Scheme.Modules.Hom.app I.unitToDualModules U) := by
  intro a b hab
  apply TopCat.Presheaf.IsSheaf.section_ext X.IsSheaf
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
  refine ⟨V, hVU, hxV, ?_⟩
  apply I.unitToDualModules_affine_injective V' htV hIV
  have hn := (Scheme.Modules.Hom.mapPresheaf I.unitToDualModules).naturality
    (homOfLE hVU).op
  calc
    _ = (Scheme.Modules.dual I.toModules).presheaf.map (homOfLE hVU).op
        (Scheme.Modules.Hom.app I.unitToDualModules U a) :=
      ConcreteCategory.congr_hom hn a
    _ = (Scheme.Modules.dual I.toModules).presheaf.map (homOfLE hVU).op
        (Scheme.Modules.Hom.app I.unitToDualModules U b) := congrArg _ hab
    _ = _ := (ConcreteCategory.congr_hom hn b).symm

/-- The literal canonical effective-divisor map is a monomorphism. -/
theorem unitToDualModules_mono_of_locally_regular
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(X, U.1), I.ideal U = Ideal.span {t}) :
    Mono I.unitToDualModules := by
  constructor
  intro N f g hfg
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  apply I.unitToDualModules_app_injective_of_locally_regular hI U
  exact congrArg (fun k => Scheme.Modules.Hom.app k U s) hfg

end AlgebraicGeometry.Scheme.IdealSheafData

#print axioms AlgebraicGeometry.Scheme.IdealSheafData.unitToDualModules_affine_injective
#print axioms AlgebraicGeometry.Scheme.IdealSheafData.unitToDualModules_app_injective_of_locally_regular
#print axioms AlgebraicGeometry.Scheme.IdealSheafData.unitToDualModules_mono_of_locally_regular
