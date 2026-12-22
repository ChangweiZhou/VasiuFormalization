import RequestProject.Crystalline.IntrinsicDrinfeldBasisSplit

/-! Remove the identity-test pullback from the produced torsion splitting.
The resulting isomorphism retains every original basisTuple inclusion. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable (n : ℕ) [Etale (G.torsion n).hom]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)

theorem IsDrinfeldBasisOver.exists_actualTorsionSplit
    (hb : G.IsDrinfeldBasisOver n (𝟙 _) P Q) :
    ∃ e : (∐ fun _ : Fin (n*n) => Spec (CommRingCat.of R)) ≅ G.torsionCarrier n,
      ∀ i, Sigma.ι (fun _ : Fin (n*n) => Spec (CommRingCat.of R)) i ≫
        e.hom ≫ G.torsionIncl n =
          G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 _) P Q i := by
  obtain ⟨e,he,hlabel⟩ := hb.exists_splitTorsion G
  refine ⟨e ≪≫ asIso (pullback.fst (G.torsion n).hom (𝟙 _)), ?_⟩
  intro i
  simpa only [Iso.trans_hom, asIso_hom, Category.assoc] using! hlabel i

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.IsDrinfeldBasisOver.exists_actualTorsionSplit
