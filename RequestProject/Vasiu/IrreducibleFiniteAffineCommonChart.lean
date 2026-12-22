import RequestProject.Vasiu.FiniteChartCommonDenseOpen
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! Actual finite nonempty affine chart data on an irreducible qcqs scheme.
Empty members of the compactness-produced cover are removed. The common
open is the literal finite intersection, not an independently chosen chart. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable {X : Scheme.{u}} [IrreducibleSpace X]

theorem irreducible_exists_finite_nonempty_affine_cover [CompactSpace X] :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.affineOpens),
      (∀ i, ((U i).1 : Set X).Nonempty) ∧
      (⨆ i, (U i).1) = ⊤ ∧
      IsDominant (Finset.univ.inf (fun i => (U i).1)).ι := by
  classical
  obtain ⟨s,hs,hcover⟩ :=
    (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : X.Opens))).mp
      (show IsCompact ((⊤ : X.Opens) : Set X) from isCompact_univ)
  let t : Set X.affineOpens := {U | U ∈ s ∧ (U.1 : Set X).Nonempty}
  have ht : t.Finite := hs.subset (fun _ h => h.1)
  letI : Fintype t := ht.fintype
  let U : t → X.affineOpens := fun i => i.1
  have hne (i : t) : ((U i).1 : Set X).Nonempty := i.2.2
  have hcov : (⨆ i, (U i).1) = ⊤ := by
    apply le_antisymm le_top
    intro x hx
    have hx' : x ∈ (⨆ i ∈ s, (i : X.Opens)) := by
      rw [← hcover]
      trivial
    obtain ⟨i,hi,hxi⟩ : ∃ i : X.affineOpens, ∃ _ : i ∈ s, x ∈ i.1 := by
      simpa only [Opens.mem_iSup] using! hx'
    exact Opens.mem_iSup.mpr ⟨⟨i,hi,⟨x,hxi⟩⟩,hxi⟩
  exact ⟨t,inferInstance,U,hne,hcov,
    finiteChart_commonOpen_dominant (fun i => (U i).1) Finset.univ (fun i _ => hne i)⟩

variable {R : Type u} [CommRing R] (p : X ⟶ Spec (.of R))
  [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]

theorem irreducible_exists_finite_affine_common_chart_data :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.affineOpens),
      (∀ i, ((U i).1 : Set X).Nonempty) ∧
      (⨆ i, (U i).1) = ⊤ ∧
      IsDominant (Finset.univ.inf (fun i => (U i).1)).ι ∧
      ∀ i, QuasiCompact (U i).1.ι ∧
        QuasiCompact ((U i).1.ι ≫ p) ∧ QuasiSeparated ((U i).1.ι ≫ p) ∧
        LocallyOfFinitePresentation ((U i).1.ι ≫ p) := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  obtain ⟨ι,hι,U,hne,hcov,hdense⟩ := irreducible_exists_finite_nonempty_affine_cover (X := X)
  letI : Fintype ι := hι
  refine ⟨ι,hι,U,hne,hcov,hdense,?_⟩
  intro i
  letI : IsAffine (U i).1.toScheme := (U i).2
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

end VasiuICM
#print axioms VasiuICM.irreducible_exists_finite_affine_common_chart_data
