import RequestProject.Vasiu.PrincipalPartsMVOffIdentityDifference
import RequestProject.Vasiu.OriginalParameterDifferentialTraceMV
import RequestProject.Vasiu.IdentityInfinityChartOffIdentity

/-! The actual first-minus-second MV trace equals its SAME zero-chart local
term. The infinity coefficient is produced on the whole infinity chart and
its residue vanishes by the checked actual sheaf restriction theorem. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]

theorem PrincipalPartsMVWitness.traceResidue_eq_left
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] (hbase : g ≫ p1Struct K = A.hom)
    (s : Spec (.of K)) (hs : g (A.one s) = origin K)
    (T : (Scheme.Modules.pushforward g).obj A.hom.kaehler ⟶ (p1Struct K).kaehler)
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n,⊤))
    (w : A.PrincipalPartsMVWitness n (g ⁻¹ᵁ U₀ K) (g ⁻¹ᵁ U₁ K)
      (finite_preimage_standardCharts K g).2.2 z)
    (ω : Γ(A.hom.kaehler,⊤)) (f0 : Γ(A.carrier,g ⁻¹ᵁ targetOverlap K))
    (hf0 : (A.identityDivisorModule n).presheaf.map
      (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))).op w.left =
      f0 • Scheme.Modules.Hom.app (A.unitToIdentityDivisor n)
        (g ⁻¹ᵁ targetOverlap K) (1 : Γ(A.carrier,g ⁻¹ᵁ targetOverlap K))) :
    originalOverlapTraceResidue K A.hom g hbase T
      (Scheme.Modules.Hom.app (Scheme.Modules.unitHomOfTopSection ω)
        (sourceChartOverlap K g) w.overlap) =
    originalPreimageOverlapTraceResidue K A.hom g hbase T
      (f0 • A.hom.kaehler.presheaf.map
        (homOfLE (show g ⁻¹ᵁ targetOverlap K ≤ ⊤ from le_top)).op ω) := by
  let O := g ⁻¹ᵁ targetOverlap K
  let hO : O ≤ sourceChartOverlap K g :=
    le_inf (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))
      (g.preimage_mono (show targetOverlap K ≤ U₁ K from inf_le_right))
  obtain ⟨f1,hf1,hdiff⟩ := PrincipalPartsMVWitness.offIdentity_difference A n (g ⁻¹ᵁ U₀ K) (g ⁻¹ᵁ U₁ K)
    (finite_preimage_standardCharts K g).2.2 z w hO
    (A.infinityChart_preimage_off_identity g s hs) f0 hf0
  have heq : eqToHom (g.preimage_inf (U := U₀ K) (V := U₁ K)) = homOfLE hO :=
    Subsingleton.elim _ _
  rw [originalOverlapTraceResidue_apply, heq, ← moduleHom_app_restrict,
    hdiff, map_sub, map_sub]
  have hright : originalPreimageOverlapTraceResidue K A.hom g hbase T
      (Scheme.Modules.Hom.app (Scheme.Modules.unitHomOfTopSection ω) O
        (A.carrier.presheaf.map (homOfLE (hO.trans inf_le_right)).op f1)) = 0 := by
    have hh := moduleHom_app_restrict
      (M := (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules))
      (N := A.hom.kaehler) (Scheme.Modules.unitHomOfTopSection ω)
      (U := g ⁻¹ᵁ U₁ K) (V := O) (hO.trans inf_le_right) f1
    exact (congrArg (originalPreimageOverlapTraceResidue K A.hom g hbase T) hh).trans (by
      exact originalPreimageOverlapTraceResidue_oneRestriction K A.hom g hbase T
        (Scheme.Modules.Hom.app (Scheme.Modules.unitHomOfTopSection ω) (g ⁻¹ᵁ U₁ K) f1))
  rw [hright, sub_zero, Scheme.Modules.unitHomOfTopSection_app]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsMVWitness.traceResidue_eq_left
