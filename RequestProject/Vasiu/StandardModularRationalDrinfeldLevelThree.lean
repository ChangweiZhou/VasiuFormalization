import RequestProject.Crystalline.IntrinsicDrinfeldBasisOfGlobalSections
import RequestProject.Crystalline.DrinfeldIndexArithmetic
import RequestProject.Vasiu.StandardModularIntrinsicLevelThreeGroup
import RequestProject.Vasiu.StandardModularUniversalDrinfeldTower

/-! # An actual rational level-three point of the represented Drinfeld tower

The checked nine-section table is identified with the intrinsic linear
combinations. Its existing kernel isomorphism supplies disjoint coverage, so
the exact graph-product ideal is the intrinsic torsion ideal. The resulting
point classifies a section of the original chosen representing package.

This statement is over `CoordinateRing ℚ`, definitionally the coefficient ring
of the checked table. It makes no assertion of descent to an arbitrary `R`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.StandardModularFineLevelThreeScheme

open WeierstrassCubic FiniteSplitSchemeComparison
local instance : universalCurve.IsElliptic := universalCurve_isElliptic
local notation "A₃" => CoordinateRing
local notation "S₃" => Spec (CommRingCat.of A₃)
local notation "G₃" => projectiveCommGroupScheme universalCurve
local notation "K₃" => projectiveTorsionScheme universalCurve 3
local notation "L₃" => ZMod 3 × ZMod 3

/-- The existing projective section, retained on the actual curve carrier. -/
def rationalLevelSection (g : L₃) : SchemeHomOver (𝟙 S₃) (G₃).hom :=
  ⟨universalProjectiveSection (toIdx g), universalProjectiveSection_over (toIdx g)⟩

theorem rationalLevelSection_zero :
    rationalLevelSection 0 = (G₃).toAnthropicRelativeGroupLaw.one (𝟙 S₃) := by
  apply Subtype.ext
  change yOriginSection universalCurve = (𝟙 S₃) ≫ yOriginSection universalCurve
  exact (Category.id_comp _).symm

theorem rationalLevelSection_mul (g h : L₃) :
    (G₃).toAnthropicRelativeGroupLaw.mul (𝟙 S₃)
      (rationalLevelSection g) (rationalLevelSection h) = rationalLevelSection (g + h) := by
  apply Subtype.ext
  change universalProjectiveSectionPair (toIdx g) (toIdx h) ≫
    projectiveAddition universalCurve = universalProjectiveSection (toIdx (g + h))
  rw [universalProjectiveSection_add]
  exact congrArg universalProjectiveSection (secIdxEquiv.map_add g h).symm

theorem rationalLevelSection_nsmul (m : ℕ) (g : L₃) :
    (G₃).toAnthropicRelativeGroupLaw.nsmul (𝟙 S₃) m (rationalLevelSection g) =
      rationalLevelSection (m • g) := by
  induction m with
  | zero =>
    simpa only [RelativeGroupLaw.nsmul_zero, zero_nsmul] using! rationalLevelSection_zero.symm
  | succ m ih =>
    rw [RelativeGroupLaw.nsmul_succ, ih, rationalLevelSection_mul, succ_nsmul]

theorem rationalLevelSection_linComb (a b : ℕ) :
    (G₃).toAnthropicRelativeGroupLaw.linCombOver (𝟙 S₃)
      (rationalLevelSection (1, 0)) (rationalLevelSection (0, 1)) a b =
        rationalLevelSection ((a : ZMod 3), (b : ZMod 3)) := by
  rw [RelativeGroupLaw.linCombOver, rationalLevelSection_nsmul,
    rationalLevelSection_nsmul, rationalLevelSection_mul]
  congr 1
  ext <;> simp [nsmul_eq_mul]

/-- The table indices are the exact indices in the intrinsic divisor definition. -/
theorem rationalLevelSection_basisTuple (g : L₃) :
    (G₃).toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 S₃)
      (rationalLevelSection (1, 0)) (rationalLevelSection (0, 1))
      (DrinfeldIndex.pairEquiv g) =
        universalProjectiveSection (toIdx g) := by
  simp only [RelativeGroupLaw.basisTupleOver,
    DrinfeldIndex.pairEquiv_val_div,
    DrinfeldIndex.pairEquiv_val_mod,
    rationalLevelSection_linComb, ZMod.natCast_zmod_val]
  rfl

private def rationalKernelCoproduct : (∐ fun _ : L₃ => S₃) ⟶ (K₃).carrier :=
  sigmaSpec (fun _ : L₃ => CommRingCat.of A₃) ≫ intrinsicLevelBasisMorphism

private instance rationalKernelCoproduct_isIso : IsIso rationalKernelCoproduct := by
  dsimp only [rationalKernelCoproduct]
  infer_instance

private theorem rationalKernelCoproduct_component (g : L₃) :
    Sigma.ι (fun _ : L₃ => S₃) g ≫ rationalKernelCoproduct = intrinsicLevelKernelSection g := by
  rw [rationalKernelCoproduct, ← Category.assoc, ι_sigmaSpec]
  rfl

theorem intrinsicLevelKernelSection_disjoint : Pairwise fun g h : L₃ =>
    Disjoint (Set.range (intrinsicLevelKernelSection g))
      (Set.range (intrinsicLevelKernelSection h)) := by
  intro g h hgh
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ heq
  have heq' : rationalKernelCoproduct (Sigma.ι (fun _ : L₃ => S₃) g x) =
      rationalKernelCoproduct (Sigma.ι (fun _ : L₃ => S₃) h y) := by
    simpa only [← Scheme.Hom.comp_apply, rationalKernelCoproduct_component] using! heq
  have hι := rationalKernelCoproduct.isOpenEmbedding.injective heq'
  have hs := (sigmaι_eq_iff (fun _ : L₃ => S₃) g h x y).mp hι
  exact hgh (congrArg Sigma.fst hs)

theorem intrinsicLevelKernelSection_cover (x : (K₃).carrier) :
    ∃ g y, intrinsicLevelKernelSection g y = x := by
  obtain ⟨⟨g, y⟩, hy⟩ :=
    (sigmaMk (fun _ : L₃ => S₃)).surjective ((inv rationalKernelCoproduct) x)
  refine ⟨g, y, ?_⟩
  calc
    intrinsicLevelKernelSection g y =
        rationalKernelCoproduct (Sigma.ι (fun _ : L₃ => S₃) g y) :=
      congrArg (fun q : S₃ ⟶ (K₃).carrier => q y)
        (rationalKernelCoproduct_component g).symm
    _ = rationalKernelCoproduct ((inv rationalKernelCoproduct) x) := by
      exact congrArg rationalKernelCoproduct (by simpa only [sigmaMk_mk] using! hy)
    _ = x := congrArg (fun q : (K₃).carrier ⟶ (K₃).carrier => q x)
      (IsIso.inv_hom_id rationalKernelCoproduct)

/-- The two specified sections satisfy the genuine intrinsic divisor equality. -/
theorem rationalLevelThree_isDrinfeldBasis :
    (G₃).IsDrinfeldBasisOver 3 (𝟙 S₃)
      (rationalLevelSection (1, 0)) (rationalLevelSection (0, 1)) := by
  haveI : IsSeparated (G₃).hom := inferInstanceAs
    (IsSeparated (StandardModularUniversalProjectiveCurve.universalAbelianScheme ℚ).hom)
  haveI : Etale ((G₃).torsion 3).hom :=
    StandardModularUniversalProjectiveCurve.universalAbelianScheme_torsion_etale ℚ 3 three_isUnit
  let e := DrinfeldIndex.pairEquiv (n := 3)
  apply (G₃).isDrinfeldBasisOver_id_of_kernel_sections 3
    (rationalLevelSection (1, 0)) (rationalLevelSection (0, 1))
    (fun i => intrinsicLevelKernelSection (e.symm i))
  · intro i
    exact intrinsicLevelKernelSection_over _
  · intro i
    change intrinsicLevelKernelSection (e.symm i) ≫
      projectiveTorsionInclusion universalCurve 3 = _
    rw [intrinsicLevelKernelSection_inclusion]
    simpa only [e, Equiv.apply_symm_apply] using!
      (rationalLevelSection_basisTuple (e.symm i)).symm
  · intro i j hij
    exact intrinsicLevelKernelSection_disjoint (fun h => hij (e.symm.injective h))
  · intro x
    obtain ⟨g, y, hy⟩ := intrinsicLevelKernelSection_cover x
    exact ⟨e g, y, by simpa only [Equiv.symm_apply_apply] using! hy⟩

end VasiuICM.StandardModularFineLevelThreeScheme

namespace VasiuICM.StandardModularUniversalProjectiveCurve

open StandardModularIntegralLevelThree
local notation "A₃" => CoordinateRing ℚ

/-- Level three is one of the original tower's invertible rational levels. -/
def rationalLevelThree : UnitDrinfeldLevel ℚ :=
  ⟨3, by decide, StandardModularFineLevelThreeScheme.three_isUnit⟩

/-- An actual point of the original represented basis functor over its base. -/
def rationalLevelThreePoint : (universalDrinfeldLevelModuliDatum ℚ 3).Pt A₃ := by
  have hself : Spec.map (CommRingCat.ofHom (algebraMap A₃ A₃)) =
      𝟙 (Spec (CommRingCat.of A₃)) := by
    change Spec.map (𝟙 (CommRingCat.of A₃)) = _
    exact Spec.map_id _
  change (universalAbelianScheme ℚ).toCommGroupSchemeOver.DrinfeldPoints 3 A₃
  unfold CommGroupSchemeOver.DrinfeldPoints
  rw [hself]
  exact ⟨(StandardModularFineLevelThreeScheme.rationalLevelSection (1, 0),
    StandardModularFineLevelThreeScheme.rationalLevelSection (0, 1)),
    StandardModularFineLevelThreeScheme.rationalLevelThree_isDrinfeldBasis⟩

/-- Its classifying map uses the tower's existing chosen algebra. -/
def rationalLevelThreeEvaluation :
    (universalDrinfeldPackage ℚ rationalLevelThree).B₀ →ₐ[A₃] A₃ :=
  (universalDrinfeldPackage ℚ rationalLevelThree).classify rationalLevelThreePoint

theorem rationalLevelThreeEvaluation_classifies :
    (universalDrinfeldLevelModuliDatum ℚ 3).map rationalLevelThreeEvaluation
      (universalDrinfeldPackage ℚ rationalLevelThree).univ = rationalLevelThreePoint :=
  (universalDrinfeldPackage ℚ rationalLevelThree).map_classify rationalLevelThreePoint

/-- A section of the actual level-three object in the original rational tower. -/
def rationalLevelThreeSection : Spec (CommRingCat.of A₃) ⟶
    (universalDrinfeldTower ℚ).obj rationalLevelThree :=
  Spec.map (CommRingCat.ofHom rationalLevelThreeEvaluation.toRingHom)

@[reassoc] theorem rationalLevelThreeSection_struct :
    rationalLevelThreeSection ≫ (universalDrinfeldTower ℚ).structMor rationalLevelThree =
      𝟙 (Spec (CommRingCat.of A₃)) := by
  change Spec.map (CommRingCat.ofHom rationalLevelThreeEvaluation.toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap A₃ (universalDrinfeldPackage ℚ rationalLevelThree).B₀)) = _
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom
      (algebraMap A₃ (universalDrinfeldPackage ℚ rationalLevelThree).B₀) ≫
        CommRingCat.ofHom rationalLevelThreeEvaluation.toRingHom = 𝟙 (CommRingCat.of A₃) := by
    ext a
    exact rationalLevelThreeEvaluation.commutes a
  rw [h]
  exact Spec.map_id _

/-- The original rational level-three structure map is surjective. -/
theorem rationalLevelThree_struct_surjective :
    Function.Surjective ((universalDrinfeldTower ℚ).structMor rationalLevelThree) := by
  intro x
  exact ⟨rationalLevelThreeSection x,
    congrArg (fun q : Spec (CommRingCat.of A₃) ⟶ Spec (CommRingCat.of A₃) => q x)
      rationalLevelThreeSection_struct⟩

/-- Non-vacuity of the chosen representing algebra follows from its actual
evaluation at the globally defined basis. -/
instance rationalLevelThreePackage_nontrivial :
    Nontrivial (universalDrinfeldPackage ℚ rationalLevelThree).B₀ := by
  letI : Nontrivial A₃ := StandardModularFineLevelThreeScheme.coordinateRing_nontrivial
  exact ⟨⟨0, 1, fun h => (zero_ne_one : (0 : A₃) ≠ 1)
    ((map_zero rationalLevelThreeEvaluation).symm.trans
      ((congrArg rationalLevelThreeEvaluation h).trans
        (map_one rationalLevelThreeEvaluation)))⟩⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
