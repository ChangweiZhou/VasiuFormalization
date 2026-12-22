import RequestProject.Vasiu.NativeCyclicQuotientIdentityAffineChart
import RequestProject.Vasiu.NativeCubicCyclicQuotientNoetherianAbelianScheme
import RequestProject.Crystalline.InvertibleMultiplicationEtale

/-! Invertible torsion on the SAME produced cyclic quotient is finite étale.
The actual affine identity neighborhood and relative dimension are produced;
no target torsion-étaleness, elliptic equation, or transported group is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicQuotient_torsion_etale (N : ℕ) (hN : IsUnit (N : R)) :
    Etale ((nativeCyclicQuotientCommGroup W n hu P Q hn hb).torsion N).hom := by
  let G := nativeCyclicQuotientCommGroup W n hu P Q hn hb
  letI : SmoothOfRelativeDimension 1 G.hom :=
    nativeCyclicGluedQuotientStructure_relativeDimension_noetherian W n hu P Q hn hb
  let Y := nativeCyclicQuotientChartPair W n hu P Q hn hb 1
  letI : IsAffine Y := by
    change IsAffine (nativeCyclicChartQuotient W n hu P Q hn hb 1)
    unfold nativeCyclicChartQuotient affineAutInvariantQuotient
    infer_instance
  let i : Y ⟶ G.carrier := nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 1
  let B : CommRingCat := Γ(Y,⊤)
  let p : Spec B ⟶ Spec (.of R) := Y.isoSpec.inv ≫ i ≫ G.hom
  letI : Algebra R B := (Spec.preimage p).hom.toAlgebra
  let j : Spec B ⟶ G.carrier := Y.isoSpec.inv ≫ i
  letI : IsOpenImmersion j := by
    dsimp only [j,i]
    infer_instance
  have hj : j ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    change (Y.isoSpec.inv ≫ i) ≫ G.hom = Spec.map (Spec.preimage p)
    rw [Spec.map_preimage]
    exact Category.assoc _ _ _
  have he : Set.range G.one.base ⊆ Set.range j.base := by
    intro x hx
    obtain ⟨y,hy⟩ := nativeCyclicQuotientOne_range_chartOne W n hu P Q hn hb hx
    refine ⟨Y.isoSpec.hom y,?_⟩
    have hy' : Y.isoSpec.inv (Y.isoSpec.hom y) = y := by
      simpa only [Scheme.Hom.comp_apply] using!
        congrArg (fun k : Y ⟶ Y => k y) Y.isoSpec.hom_inv_id
    change i (Y.isoSpec.inv (Y.isoSpec.hom y)) = x
    rw [hy']
    exact hy
  exact G.etale_torsion_of_isUnit_of_affineUnitNeighborhood B j hj he 1 N hN

theorem nativeCyclicQuotient_torsion_finiteEtale (N : ℕ) (hN : IsUnit (N : R)) :
    IsFinite ((nativeCyclicQuotientCommGroup W n hu P Q hn hb).torsion N).hom ∧
      Etale ((nativeCyclicQuotientCommGroup W n hu P Q hn hb).torsion N).hom := by
  let A := nativeCyclicQuotientAbelianSchemeNoetherian W n hu P Q hn hb
  letI : Smooth A.hom := A.smooth_hom
  letI : IsProper A.hom := A.isProper_hom
  refine ⟨A.toCommGroupSchemeOver.isFinite_torsion_of_isUnit N hN,?_⟩
  exact nativeCyclicQuotient_torsion_etale W n hu P Q hn hb N hN

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotient_torsion_etale
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotient_torsion_finiteEtale
