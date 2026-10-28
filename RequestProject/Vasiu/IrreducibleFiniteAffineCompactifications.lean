import RequestProject.Vasiu.IrreducibleFiniteAffineCommonChart
import RequestProject.Vasiu.AffineSchemeSchematicCompactification

/-! A produced finite affine cover and compactifications of those SAME
actual charts over the SAME noetherian base. This is finite Chow input
data, not a compactification or properness assertion for the whole X. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [IrreducibleSpace X]
  (p : X ⟶ Spec (.of R)) [QuasiCompact p] [QuasiSeparated p]
  [LocallyOfFinitePresentation p]

theorem irreducible_exists_finite_affine_compactifications :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.affineOpens)
      (Z : ι → Scheme.{u}) (j : ∀ i, (U i).1.toScheme ⟶ Z i)
      (q : ∀ i, Z i ⟶ Spec (.of R)),
      (∀ i, ((U i).1 : Set X).Nonempty) ∧
      (⨆ i, (U i).1) = ⊤ ∧
      IsDominant (Finset.univ.inf (fun i => (U i).1)).ι ∧
      ∀ i, IsOpenImmersion (j i) ∧ IsProper (q i) ∧
        LocallyOfFinitePresentation (q i) ∧ j i ≫ q i = (U i).1.ι ≫ p := by
  classical
  obtain ⟨ι,hι,U,hne,hcov,hdense,hprops⟩ :=
    irreducible_exists_finite_affine_common_chart_data p
  letI : Fintype ι := hι
  have H (i : ι) : ∃ (Z : Scheme.{u}) (j : (U i).1.toScheme ⟶ Z)
      (q : Z ⟶ Spec (.of R)), IsOpenImmersion j ∧ IsProper q ∧
      LocallyOfFinitePresentation q ∧ j ≫ q = (U i).1.ι ≫ p := by
    letI : IsAffine (U i).1.toScheme := (U i).2
    letI : LocallyOfFinitePresentation ((U i).1.ι ≫ p) := (hprops i).2.2.2
    exact affineScheme_exists_schematic_compactification ((U i).1.ι ≫ p)
  choose Z j q hj hq hfp hfac using H
  exact ⟨ι,hι,U,Z,j,q,hne,hcov,hdense,fun i => ⟨hj i,hq i,hfp i,hfac i⟩⟩

end VasiuICM
#print axioms VasiuICM.irreducible_exists_finite_affine_compactifications
