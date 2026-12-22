import RequestProject.Vasiu.OpenModuleHomApp
import RequestProject.Vasiu.PushforwardDifferentialLocalization
import RequestProject.Vasiu.OriginalGenericTraceScalar

/-! A chart-local trace morphism's genuine generic formula extends to every
section on a principal subopen. Actual pushforward localization supplies the
numerator; native Hom naturality and nonzero generic denominator cancel it.
No claim that a function-field module is powers-localized is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

 theorem openTraceHom_generic_on_basicOpen
    (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    (g : X ⟶ Y) [IsDominant g] [IsAffineHom g] (hg : g ≫ sY = sX)
    (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U] [Nonempty (g ⁻¹ᵁ U)]
    (a : Γ(Y,U)) [Nonempty (Y.basicOpen a)] [Nonempty (g ⁻¹ᵁ Y.basicOpen a)]
    (ha : Y.germToFunctionField U a ≠ 0)
    (φ : ((Scheme.Modules.pushforward g).obj sX.kaehler).restrict U.ι ⟶
      sY.kaehler.restrict U.ι) :
    letI : Algebra K Y.functionField :=
      (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ sY)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI := ProjectiveLine.dominantFunctionField_original_tower K sX sY g hg
    ∀ [Module.Finite Y.functionField X.functionField]
      [Algebra.IsSeparable Y.functionField X.functionField],
    (∀ s : Γ(sX.kaehler,g ⁻¹ᵁ U),
      originalAffineGenericDifferential sY U hU
        (openModuleHomApp _ _ U U φ le_rfl s) =
      FieldDifferentialTrace.traceDifferential K Y.functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ U) (hU.preimage g) s)) →
    ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ Y.basicOpen a),
      originalAffineGenericDifferential sY (Y.basicOpen a) (hU.basicOpen a)
        (openModuleHomApp _ _ U (Y.basicOpen a) φ (Y.basicOpen_le a) s) =
      FieldDifferentialTrace.traceDifferential K Y.functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ Y.basicOpen a)
          ((hU.basicOpen a).preimage g) s) := by
  letI : Algebra K Y.functionField :=
    (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ sY)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  letI := ProjectiveLine.dominantFunctionField_original_tower K sX sY g hg
  intro _ _ htop s
  let M := (Scheme.Modules.pushforward g).obj sX.kaehler
  let V := Y.basicOpen a
  let hV : IsAffineOpen V := hU.basicOpen a
  let hVU : V ≤ U := Y.basicOpen_le a
  letI : Module Γ(Y,V) Γ(M,V) := (M.val.obj (op V)).isModule
  letI : Module Γ(Y,U) Γ(M,V) :=
    Module.compHom _ (Y.presheaf.map (homOfLE hVU).op).hom
  letI : IsLocalizedModule (Submonoid.powers a) (originalModuleBasicRestriction M a) :=
    pushforward_originalDifferentialBasicRestriction_isLocalizedModule sX g U hU a
  obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, ht⟩ := IsLocalizedModule.surj
    (Submonoid.powers a) (originalModuleBasicRestriction M a) s
  let b : Γ(Y,V) := Y.presheaf.map (homOfLE hVU).op (a ^ n)
  change (g.app V b) • s = M.presheaf.map (homOfLE hVU).op t at ht
  have hres : Y.germToFunctionField V b = (Y.germToFunctionField U a) ^ n := by
    change Y.germToFunctionField V
      (Y.presheaf.map (homOfLE hVU).op (a ^ n)) = _
    rw [show Y.germToFunctionField V
        (Y.presheaf.map (homOfLE hVU).op (a ^ n)) = Y.germToFunctionField U (a ^ n) from
      Y.presheaf.germ_res_apply (homOfLE hVU) (genericPoint Y)
        ((genericPoint_spec Y).mem_open_set_iff V.isOpen |>.mpr
          (by simpa using! (inferInstance : Nonempty V))) (a ^ n), map_pow]
  have hb : IsUnit (Y.germToFunctionField V b) :=
    isUnit_iff_ne_zero.mpr (by rw [hres]; exact pow_ne_zero n ha)
  apply hb.smul_bijective.injective
  calc
    (Y.germToFunctionField V b) • originalAffineGenericDifferential sY V hV
        (openModuleHomApp M sY.kaehler U V φ hVU s) =
      originalAffineGenericDifferential sY V hV
        (openModuleHomApp M sY.kaehler U V φ hVU ((g.app V b) • s)) := by
      have hs := (openModuleHomApp M sY.kaehler U V φ hVU).map_smul b
        (show Γ(M,V) from s)
      have hd := (originalAffineGenericDifferential sY V hV).map_smul b
        (openModuleHomApp M sY.kaehler U V φ hVU s)
      exact hd.symm.trans (congrArg (originalAffineGenericDifferential sY V hV) hs.symm)
    _ = originalAffineGenericDifferential sY V hV
        (sY.kaehler.presheaf.map (homOfLE hVU).op
          (openModuleHomApp M sY.kaehler U U φ le_rfl t)) := by
      rw [ht, ← openModuleHomApp_naturality M sY.kaehler U φ hVU le_rfl]
    _ = originalAffineGenericDifferential sY U hU
        (openModuleHomApp M sY.kaehler U U φ le_rfl t) :=
      originalAffineGenericDifferential_restrict sY U V hU hV hVU _
    _ = FieldDifferentialTrace.traceDifferential K Y.functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ U) (hU.preimage g) t) := htop t
    _ = FieldDifferentialTrace.traceDifferential K Y.functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ V) (hV.preimage g)
          ((g.app V b) • s)) := by
      rw [ht]
      congr 1
      exact (originalAffineGenericDifferential_restrict sX (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)
        (hU.preimage g) (hV.preimage g) (g.preimage_mono hVU) t).symm
    _ = (Y.germToFunctionField V b) •
        FieldDifferentialTrace.traceDifferential K Y.functionField X.functionField
          (originalAffineGenericDifferential sX (g ⁻¹ᵁ V) (hV.preimage g) s) :=
      originalGenericTrace_pulledScalar K sX sY g hg V hV (hV.preimage g) b s

end VasiuICM
#print axioms VasiuICM.openTraceHom_generic_on_basicOpen
