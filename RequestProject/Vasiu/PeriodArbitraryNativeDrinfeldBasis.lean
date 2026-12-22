import RequestProject.Vasiu.PeriodArbitraryMatrixMarking
import RequestProject.Vasiu.WeierstrassCubicGeometricDrinfeldBasis
import RequestProject.Vasiu.NativeInvertibleMultiplicationSurjective
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Every explicit higher period matrix basis is a literal original native
Drinfeld graph-ideal basis. No arbitrary chosen torsion basis or rank premise
replaces the marked periods. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic

 theorem native_geometricTorsionBasis_isDrinfeldBasis
    (W : WeierstrassCurve ℂ) [W.IsElliptic] (N : ℕ) (hN : 0 < N)
    (e : ZMod N × ZMod N ≃+ Submodule.torsionBy ℤ W.toAffine.Point (N:ℤ)) :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver N (𝟙 _)
      (geometricBasisSection W e (1,0)) (geometricBasisSection W e (0,1)) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let G := projectiveCommGroupScheme W
  letI : IsProper G.hom := structureMorphism_isProper W
  letI : SmoothOfRelativeDimension 1 G.hom := projectiveScheme_structure_smoothOfRelativeDimension W
  have hu : IsUnit (N:ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  letI : IsFinite (G.torsion N).hom := G.isFinite_torsion_of_isUnit N hu
  letI : Etale (G.torsion N).hom := projectiveCommGroupScheme_torsion_etale W N hu
  let q := geometricKernelSectionEquiv W e
  let d := DrinfeldIndex.pairEquiv (n:=N)
  let k : Fin (N*N) → (Spec (CommRingCat.of ℂ) ⟶ (G.torsion N).carrier) :=
    fun i => (q (d.symm i)).val
  apply G.isDrinfeldBasisOver_id_of_kernel_sections N
    (geometricBasisSection W e (1,0)) (geometricBasisSection W e (0,1)) k
  · intro i
    exact (q (d.symm i)).property
  · intro i
    dsimp only [k,q]
    rw [geometricKernelSectionEquiv_incl]
    simpa only [G,d,Equiv.apply_symm_apply] using!
      (geometricBasisSection_basisTuple W e (d.symm i)).symm
  · intro i j hij
    exact schemeSections_disjoint_of_injective (G.torsion N).hom
      (fun i => q (d.symm i)) (q.injective.comp d.symm.injective) hij
  · exact finiteScheme_sections_cover_of_surjective (G.torsion N).hom
      (fun i => q (d.symm i)) (q.surjective.comp d.symm.surjective)

end VasiuICM.WeierstrassCubic
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic
local instance arbitraryPeriodNativeBasisElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem periodLevelMatrix_isDrinfeldBasis (J : HodgeDomain) (N : ℕ) (hN : 0 < N)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    (projectiveCommGroupScheme (model J)).IsDrinfeldBasisOver N (𝟙 _)
      (affinePointToSection (model J) (periodLevelMatrixPoint J N hN C (1,0)))
      (affinePointToSection (model J) (periodLevelMatrixPoint J N hN C (0,1))) :=
  native_geometricTorsionBasis_isDrinfeldBasis (model J) N hN (periodLevelMatrixTorsionEquiv J N hN C)

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodLevelMatrix_isDrinfeldBasis
