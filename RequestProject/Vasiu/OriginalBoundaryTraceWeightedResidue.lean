import RequestProject.Vasiu.OriginalLocalLiftTraceWeightedResidue
import RequestProject.Vasiu.PrincipalPartsMVTraceLeftTerm

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact numerical trace of the ORIGINAL differential boundary for the SAME
MV witness and supplied ω. The original first-minus-second infinity term is
proved to vanish. No global principal-parts quotient comparison is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine PolynomialJet
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (P1Proj K) := p1_isIntegral K

theorem exists_identity_boundary_trace_weightedResidue
    (s : Spec (.of K)) (t : A.carrier.presheaf.stalk (A.one s)) (ht : t ≠ 0)
    (htmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t})
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hbase : g ≫ p1Struct K = A.hom) :
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    A.carrier.fromSpecStalk (A.one s) ≫ g =
      genericParameterMap K (A.carrier.presheaf.stalk (A.one s)) t →
    letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField,
    let T := parameterMapDifferentialSheafTrace K A.hom g hbase hsep
    let W := g ⁻¹ᵁ U₀ K
    let O := g ⁻¹ᵁ targetOverlap K
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
    let b := chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X
    let htreg : t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) :=
      mem_nonZeroDivisors_iff_ne_zero.mpr ht
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    ∃ (σ : A.carrier.presheaf.stalk (A.one s) →ₐ[K] K)
      (hI : RingHom.ker σ.toRingHom = Ideal.span {t}),
      ∀ n : ℕ, 0 < n → ∃ (hx : A.one s ∈ W) (hb : b ∈ A.one.ker.ideal ⟨W,hW⟩),
        letI : Algebra (A.carrier.presheaf.stalk (A.one s)) (PowerSeries K) :=
          (principalAugmentationTaylor σ htreg hI).toRingHom.toAlgebra
        ∀ (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
          (z : Γ(A.identityPrincipalPartsModule n,⊤))
          (w : A.PrincipalPartsMVWitness n (g ⁻¹ᵁ U₀ K) (g ⁻¹ᵁ U₁ K)
            (finite_preimage_standardCharts K g).2.2 z),
          parameterMapDifferentialExtTrace K A.hom g hbase hsep
            (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω n z) =
              principalAugmentationWeightedJetResidue σ htreg hI (n-1)
                (principalAugmentationTaylorDifferential σ htreg hI
                  (originalGlobalStalkDifferential A.hom ω W hW (A.one s) hx))
                (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom)^(n-1+1))
                  (A.carrier.presheaf.germ W (A.one s) hx
                    (A.identityDivisorNumerator n ⟨W,hW⟩ b hb w.left))) := by
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  intro halign
  letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep
  dsimp only
  let T := parameterMapDifferentialSheafTrace K A.hom g hbase hsep
  have hnu : ¬ IsUnit t := by
    apply (IsLocalRing.mem_maximalIdeal _).mp
    rw [htmax]
    exact Ideal.subset_span (Set.mem_singleton t)
  have horigin := RationalExtension.image_eq_origin_of_stalk_alignment K (A.one s) t hnu g halign
  obtain ⟨σ,hI,hlocal⟩ := A.exists_identity_localLift_trace_weightedResidue
    s t ht htmax g hbase halign hsep
  refine ⟨σ,hI,?_⟩
  intro n hn
  obtain ⟨hx,hb,hresidue⟩ := hlocal n hn
  refine ⟨hx,hb,?_⟩
  try dsimp only
  intro ω hω z w
  obtain ⟨f0,hf0,hres⟩ := hresidue ω w.left
  rw [A.parameterMapDifferentialExtTrace_principalPartsMV g hbase hsep ω hω n z w]
  exact (PrincipalPartsMVWitness.traceResidue_eq_left A g hbase s horigin T n z w ω f0 hf0).trans hres

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identity_boundary_trace_weightedResidue
