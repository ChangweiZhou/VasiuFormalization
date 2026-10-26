import RequestProject.Vasiu.OriginalOverlapPoleExtraction
import RequestProject.Vasiu.IdentityDivisorNumeratorFrameCoefficient
import RequestProject.Vasiu.IdentityInfinityChartOffIdentity

/-! SAME original divisor lift, coordinate numerator, and supplied global ω.
The overlap pole equation is derived from the actual identity-ideal evaluation;
no pole, inverse, scalar-square, or trace-comparison premise is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K]
    (A : AbelianSchemeCore (Spec (.of K))) [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisor_overlap_pole
    (g : A.carrier ⟶ P1Proj K) [IsFinite g]
    (s : Spec (.of K)) (hs : g (A.one s) = origin K)
    (T : (Scheme.Modules.pushforward g).obj A.hom.kaehler ⟶ (p1Struct K).kaehler)
    (n : ℕ) (hn : 0 < n) (ω : Γ(A.hom.kaehler,⊤)) :
    let W := g ⁻¹ᵁ U₀ K
    let O := g ⁻¹ᵁ targetOverlap K
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
    let b := chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X
    ∀ hb : b ∈ A.one.ker.ideal ⟨W,hW⟩,
    ∀ a : Γ(A.identityDivisorModule n,W),
    let c := A.identityDivisorNumerator n ⟨W,hW⟩ b hb a
    let wW := A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω
    let wO := A.hom.kaehler.presheaf.map (homOfLE (show O ≤ ⊤ from le_top)).op ω
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    ∃ (f : Γ(A.carrier,O)) (p : Polynomial K),
      (A.identityDivisorModule n).presheaf.map
        (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))).op a =
        f • Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) O (1 : Γ(A.carrier,O)) ∧
      pushforwardHomSectionMap g A.hom.kaehler (p1Struct K).kaehler T (U₀ K) (c • wW) =
        chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 p •
          chartDifferentialGenerator K 0 1 zero_ne_one_fin2 ∧
      targetOverlapResidue K
        (pushforwardHomSectionMap g A.hom.kaehler (p1Struct K).kaehler T
          (targetOverlap K) (f • wO)) = p.coeff (n-1) := by
  let W := g ⁻¹ᵁ U₀ K
  let O := g ⁻¹ᵁ targetOverlap K
  let hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
  let b := chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X
  dsimp only
  intro hb a
  let c := A.identityDivisorNumerator n ⟨W,hW⟩ b hb a
  let wW := A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω
  let wO := A.hom.kaehler.presheaf.map (homOfLE (show O ≤ ⊤ from le_top)).op ω
  let hOW : O ≤ W := g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left)
  have hOff : ∀ p ∈ O, p ∉ Set.range A.one.base := by
    intro p hp
    exact A.infinityChart_preimage_off_identity g s hs p
      (g.preimage_mono (show targetOverlap K ≤ U₁ K from inf_le_right) hp)
  obtain ⟨f,hf,hc⟩ := A.identityDivisorNumerator_frame_coefficient n ⟨W,hW⟩ b hb a hOW hOff
  have hw : A.hom.kaehler.presheaf.map (homOfLE hOW).op wW = wO := by
    dsimp only [wW,wO]
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
    rfl
  have hpole : A.hom.kaehler.presheaf.map (homOfLE hOW).op (c • wW) =
      (A.carrier.presheaf.map (homOfLE hOW).op b)^n • (f • wO) := by
    rw [Scheme.Modules.map_smul, hw, hc, smul_smul, mul_comm f]
  obtain ⟨p,hp,hres⟩ := originalOverlap_pole_extraction K A.hom g T n hn
    (c • wW) (f • wO) hpole
  exact ⟨f,p,hf,hp,hres⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_overlap_pole
