import RequestProject.Reuse.RootsOfUnityDivisibilityInclusion
import RequestProject.Reuse.RootsOfUnityIntrinsicMultiplication

/-! Intrinsic torsion of roots of unity, compared through the literal coordinate inclusion. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R] {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ∣ n)

/-- Every killed point has a unique lift through the literal divisibility inclusion. -/
theorem rootsUnityInclusion_existsUnique_lift
    (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R n).overObj)
    (ha : a ≫ (rootsUnityCommGroupScheme R n).mulByNOver m = 1) :
    ∃! b : Y ⟶ (rootsUnityCommGroupScheme R m).overObj,
      b ≫ rootsUnityInclusionOver R hmn = a := by
  letI := rootsUnityGrpObj R m
  letI := rootsUnityGrpObj R n
  have hp : (rootsUnitySchemePointEquiv R n Y a) ^ m = 1 := by
    rw [← rootsUnity_mulByN_point, ha, rootsUnitySchemePointEquiv_one]
  have hu : (rootsUnitySchemePointEquiv R n Y a).val ^ m = 1 :=
    congrArg Subtype.val hp
  let x : rootsOfUnity m Γ(Y.left, ⊤) := ⟨(rootsUnitySchemePointEquiv R n Y a).val, hu⟩
  let b := (rootsUnitySchemePointEquiv R m Y).symm x
  have hb : rootsUnitySchemePointEquiv R m Y b = x :=
    (rootsUnitySchemePointEquiv R m Y).apply_symm_apply x
  have hba : b ≫ rootsUnityInclusionOver R hmn = a := by
    apply (rootsUnitySchemePointEquiv R n Y).injective
    apply rootsOfUnity.coe_injective
    dsimp only
    rw [rootsUnityInclusion_point_value, hb]
  refine ⟨b, hba, ?_⟩
  intro c hc
  apply (rootsUnitySchemePointEquiv R m Y).injective
  apply rootsOfUnity.coe_injective
  dsimp only
  rw [← rootsUnityInclusion_point_value R hmn Y c,
    ← rootsUnityInclusion_point_value R hmn Y b, hc, hba]

/-- The inclusion is killed by the source order in the target group. -/
theorem rootsUnityInclusion_comp_mulByN :
    rootsUnityInclusionOver R hmn ≫ (rootsUnityCommGroupScheme R n).mulByNOver m = 1 := by
  letI := rootsUnityGrpObj R m
  letI := rootsUnityGrpObj R n
  let Y := (rootsUnityCommGroupScheme R m).overObj
  apply (rootsUnitySchemePointEquiv R n Y).injective
  rw [rootsUnity_mulByN_point, rootsUnitySchemePointEquiv_one]
  apply rootsOfUnity.coe_injective
  dsimp only
  change (rootsUnitySchemePointEquiv R n Y (rootsUnityInclusionOver R hmn)).val.val ^ m = 1
  have hv := rootsUnityInclusion_point_value R hmn Y (𝟙 Y)
  rw [Category.id_comp] at hv
  rw [hv]
  exact (mem_rootsOfUnity' m (rootsUnitySchemePointEquiv R m Y (𝟙 Y)).val).mp
    (rootsUnitySchemePointEquiv R m Y (𝟙 Y)).property

/-- The actual intrinsic torsion is the smaller roots-of-unity group over the same base. -/
theorem rootsUnity_exists_intrinsicTorsionIso :
    ∃ e : (rootsUnityCommGroupScheme R m).overObj ≅
        ((rootsUnityCommGroupScheme R n).torsion m).overObj,
      e.hom ≫ (rootsUnityCommGroupScheme R n).torsionInclOver m =
        rootsUnityInclusionOver R hmn ∧
      e.inv ≫ rootsUnityInclusionOver R hmn =
        (rootsUnityCommGroupScheme R n).torsionInclOver m ∧
      IsMonHom e.hom ∧ IsMonHom e.inv := by
  let G := rootsUnityCommGroupScheme R n
  let M := rootsUnityCommGroupScheme R m
  let i := G.torsionInclOver m
  let j := rootsUnityInclusionOver R hmn
  haveI : IsMonHom j := rootsUnityInclusionOver_isMonHom R hmn
  haveI : Mono i.left := by
    change Mono (G.torsionIncl m)
    infer_instance
  haveI : Mono i := Over.mono_of_mono_left _
  haveI : IsClosedImmersion (rootsUnityInclusion R hmn) :=
    rootsUnityInclusion_isClosedImmersion R hmn
  haveI : Mono j.left := by
    change Mono (rootsUnityInclusion R hmn)
    infer_instance
  haveI : Mono j := Over.mono_of_mono_left _
  have hj : j ≫ G.mulByNOver m = 1 := rootsUnityInclusion_comp_mulByN R hmn
  let f : M.overObj ⟶ (G.torsion m).overObj :=
    (G.torsionRepresentableBy m).homEquiv.symm ⟨j, hj⟩
  have hf : f ≫ i = j :=
    congrArg Subtype.val ((G.torsionRepresentableBy m).homEquiv.apply_symm_apply ⟨j, hj⟩)
  have hi : i ≫ G.mulByNOver m = 1 := by
    apply Over.OverMorphism.ext
    exact G.torsionIncl_comp_mulByN m
  obtain ⟨b, hb, _⟩ := rootsUnityInclusion_existsUnique_lift R hmn (G.torsion m).overObj i hi
  have hfb : f ≫ b = 𝟙 M.overObj := by
    apply (cancel_mono j).1
    rw [Category.assoc, hb, hf, Category.id_comp]
  have hbf : b ≫ f = 𝟙 (G.torsion m).overObj := by
    apply (cancel_mono i).1
    rw [Category.assoc, hf, hb, Category.id_comp]
  let e : M.overObj ≅ (G.torsion m).overObj :=
    ⟨f, b, hfb, hbf⟩
  have he : e.hom ≫ i = j := hf
  haveI : IsMonHom e.hom := by
    apply isMonHom_of_pointwise
    · intro Y
      apply (cancel_mono i).1
      simp only [Category.assoc, he, MonObj.one_comp]
    · intro Y a b
      apply (cancel_mono i).1
      simp only [Category.assoc, he, MonObj.mul_comp]
  have hei : e.inv ≫ j = i := hb
  haveI : IsMonHom e.inv := by
    apply isMonHom_of_pointwise
    · intro Y
      apply (cancel_mono j).1
      simp only [Category.assoc, hei, MonObj.one_comp]
    · intro Y a b
      apply (cancel_mono j).1
      simp only [Category.assoc, hei, MonObj.mul_comp]
  exact ⟨e, hf, hb, inferInstance, inferInstance⟩
end VasiuICM
