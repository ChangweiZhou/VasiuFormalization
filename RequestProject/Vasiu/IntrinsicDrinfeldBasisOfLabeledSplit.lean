import RequestProject.Vasiu.LabeledCoproductGraphKernel
import RequestProject.Crystalline.IntrinsicDrinfeldBasisKernelGeometry

/-! The labeled converse to intrinsic basis splitting. A mere unlabeled
constant-kernel isomorphism is not enough: all actual linear-combination
sections are required as component readbacks. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]

theorem isDrinfeldBasisOver_of_labeledSplit {n : ℕ} {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t G.hom)
    (e : (∐ fun _ : Fin (n*n) => T) ≅ pullback (G.torsion n).hom t)
    (he : e.hom ≫ pullback.snd (G.torsion n).hom t =
      Sigma.desc (fun _ : Fin (n*n) => 𝟙 T))
    (hlabel : ∀ i, Sigma.ι (fun _ : Fin (n*n) => T) i ≫ e.hom ≫
      pullback.fst (G.torsion n).hom t ≫ G.torsionIncl n =
        G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i) :
    G.IsDrinfeldBasisOver n t P Q := by
  let H := G.isPullback_torsionIdealToTorsion n t
  let E := e ≪≫ H.isoPullback.symm
  let j := E.hom ≫ (G.torsionIdealOver n t).subschemeι
  have hj : ∀ i, Sigma.ι (fun _ : Fin (n*n) => T) i ≫ j =
      graphOver G.hom (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i)
        (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q i) := by
    intro i
    apply pullback.hom_ext
    · simp only [j, E, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        graphOver_fst]
      rw [← G.torsionIdealToTorsion_incl,
        H.isoPullback_inv_fst_assoc]
      exact hlabel i
    · simp only [j, E, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        graphOver_snd]
      rw [H.isoPullback_inv_snd, he, Sigma.ι_desc]
  have h := VasiuICM.labeledCoproductGraphKernel G.hom
    (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q)
    (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q) j hj
  apply (G.isDrinfeldBasisOver_iff n t P Q).mpr
  change _ = G.torsionIdealOver n t
  simp only [j, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_subschemeι] at h
  exact h

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.isDrinfeldBasisOver_of_labeledSplit
