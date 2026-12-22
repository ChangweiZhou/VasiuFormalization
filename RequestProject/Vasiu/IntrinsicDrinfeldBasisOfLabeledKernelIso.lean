import RequestProject.Vasiu.IntrinsicDrinfeldBasisOfLabeledSplit

/-! At the identity test, all component structure maps are determined by the
actual basisTuple inclusion readbacks. No additional over-base law is assumed. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
local notation "S" => Spec (CommRingCat.of R)

theorem isDrinfeldBasisOver_of_labeledKernelIso {n : ℕ}
    (P Q : SchemeHomOver (𝟙 S) G.hom)
    (e : (∐ fun _ : Fin (n*n) => S) ≅ (G.torsion n).carrier)
    (hlabel : ∀ i, Sigma.ι (fun _ : Fin (n*n) => S) i ≫ e.hom ≫ G.torsionIncl n =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q i) :
    G.IsDrinfeldBasisOver n (𝟙 S) P Q := by
  let E := e ≪≫ (asIso (pullback.fst (G.torsion n).hom (𝟙 S))).symm
  have he : e.hom ≫ (G.torsion n).hom = Sigma.desc (fun _ : Fin (n*n) => 𝟙 S) := by
    apply Sigma.hom_ext
    intro i
    have hstr : G.torsionIncl n ≫ G.hom = (G.torsion n).hom :=
      G.torsionIncl_comp_hom n
    have h := congrArg (fun f => f ≫ G.hom) (hlabel i)
    simpa only [Category.assoc, hstr,
      G.toAnthropicRelativeGroupLaw.basisTupleOver_over, Sigma.ι_desc] using h
  apply G.isDrinfeldBasisOver_of_labeledSplit (𝟙 S) P Q E
  · have hp : pullback.snd (G.torsion n).hom (𝟙 S) =
        pullback.fst (G.torsion n).hom (𝟙 S) ≫ (G.torsion n).hom := by
      simpa using! (pullback.condition (f := (G.torsion n).hom) (g := 𝟙 S)).symm
    simpa only [E, Iso.trans_hom, Iso.symm_hom, asIso_inv, hp,
      Category.assoc, IsIso.inv_hom_id_assoc] using he
  · intro i
    simpa only [E, Iso.trans_hom, Iso.symm_hom, asIso_inv,
      Category.assoc, IsIso.inv_hom_id_assoc] using hlabel i

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.isDrinfeldBasisOver_of_labeledKernelIso
