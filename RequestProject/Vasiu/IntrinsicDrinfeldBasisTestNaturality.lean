import RequestProject.Crystalline.IntrinsicDrinfeldBasis
import RequestProject.Reuse.AnthropicGraphBaseChange

/-! Intrinsic full bases restrict along arbitrary maps of test schemes by
literal graph-product and kernel-ideal pullback. No level invertibility,
etaleness, flatness, or reducedness is assumed. The group carrier is unchanged. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (.of R))) [IsSeparated G.hom]
  {T T' : Scheme.{u}} (t : T ⟶ Spec (.of R)) (t' : T' ⟶ Spec (.of R))
  (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')

theorem basisTupleOver_test_natural (n : ℕ) (P Q : SchemeHomOver t G.hom)
    (i : Fin (n*n)) :
    ψ ≫ G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n t'
        (schemeHomOverComp ψ hψ P) (schemeHomOverComp ψ hψ Q) i := by
  have h : schemeHomOverComp ψ hψ
      (G.toAnthropicRelativeGroupLaw.linCombOver t P Q (i.val / n) (i.val % n)) =
      G.toAnthropicRelativeGroupLaw.linCombOver t'
        (schemeHomOverComp ψ hψ P) (schemeHomOverComp ψ hψ Q) (i.val / n) (i.val % n) := by
    simp only [RelativeGroupLaw.linCombOver,
      RelativeGroupLaw.mul_natural,RelativeGroupLaw.nsmul_natural]
  exact congrArg Subtype.val h

theorem basisDivisorOver_test_comap (n : ℕ) (P Q : SchemeHomOver t G.hom) :
    (G.basisDivisorOver n t P Q).comap (mapOnProdOver G.hom ψ hψ) =
      G.basisDivisorOver n t' (schemeHomOverComp ψ hψ P) (schemeHomOverComp ψ hψ Q) := by
  unfold basisDivisorOver RelativeGroupLaw.basisDivisorOver
  rw [prodKerGraph_comap_mapOnProdOver]
  have ht : (fun i : Fin (n*n) =>
      ψ ≫ G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i) =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n t'
        (schemeHomOverComp ψ hψ P) (schemeHomOverComp ψ hψ Q) := by
    funext i
    exact G.basisTupleOver_test_natural t t' ψ hψ n P Q i
  congr 1

/-- The original torsion kernel itself is unchanged; only its test pullback moves. -/
theorem torsionIdealOver_test_comap (n : ℕ) :
    (G.torsionIdealOver n t).comap (mapOnProdOver G.hom ψ hψ) =
      G.torsionIdealOver n t' := by
  unfold torsionIdealOver
  rw [← Scheme.IdealSheafData.comap_comp,mapOnProdOver_fst]

theorem IsDrinfeldBasisOver.test_natural
    (n : ℕ) (P Q : SchemeHomOver t G.hom)
    (hb : G.IsDrinfeldBasisOver n t P Q) :
    G.IsDrinfeldBasisOver n t' (schemeHomOverComp ψ hψ P) (schemeHomOverComp ψ hψ Q) := by
  apply (G.isDrinfeldBasisOver_iff n t' _ _).mpr
  have hh := congrArg (fun I => I.comap (mapOnProdOver G.hom ψ hψ))
    ((G.isDrinfeldBasisOver_iff n t P Q).mp hb)
  try dsimp only at hh
  rwa [G.basisDivisorOver_test_comap t t' ψ hψ,
    G.torsionIdealOver_test_comap t t' ψ hψ] at hh

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.basisTupleOver_test_natural
#print axioms VasiuICM.CommGroupSchemeOver.basisDivisorOver_test_comap
#print axioms VasiuICM.CommGroupSchemeOver.torsionIdealOver_test_comap
#print axioms VasiuICM.CommGroupSchemeOver.IsDrinfeldBasisOver.test_natural
