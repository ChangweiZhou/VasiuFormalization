import RequestProject.Vasiu.AbelianArbitraryDimensionFiniteAtlas

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A single finite enumeration of the actual affine charts, their pair
intersections and triple intersections. Every label keeps the original open
and its actual sections algebra. No relative-dimension-one hypothesis. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R]

structure OriginalActualAtlasFiniteLabels (A : AbelianSchemeCore (Spec (.of R))) where
  cover : Scheme.OpenCover.{u,u} A.carrier
  chartOpen : cover.I₀ → A.carrier.affineOpens
  finite_chartIndex : Finite cover.I₀
  chartOpen_eq_cover : ∀ i, (chartOpen i).1 = (cover.f i).opensRange
  chartOpen_iSup : (⨆ i, (chartOpen i).1) = ⊤
  size : ℕ
  enumeration :
    (cover.I₀ ⊕ ((cover.I₀ × cover.I₀) ⊕ (cover.I₀ × cover.I₀ × cover.I₀))) ≃ Fin size
  W : Fin size → A.carrier.affineOpens
  chart_readback : ∀ i, (W (enumeration (.inl i))).1 = (chartOpen i).1
  pair_readback : ∀ i j,
    (W (enumeration (.inr (.inl (i,j))))).1 = (chartOpen i).1 ⊓ (chartOpen j).1
  triple_readback : ∀ i j k,
    (W (enumeration (.inr (.inr (i,j,k))))).1 =
      ((chartOpen i).1 ⊓ (chartOpen j).1) ⊓ (chartOpen k).1
  sections_finitePresentation : ∀ n,
    letI := A.hom.sectionsAlgebra (W n).1
    Algebra.FinitePresentation R Γ(A.carrier,(W n).1)

namespace OriginalActualAtlasFiniteLabels
variable {A : AbelianSchemeCore (Spec (.of R))} (D : OriginalActualAtlasFiniteLabels A)

def chartLabel (i : D.cover.I₀) : Fin D.size := D.enumeration (.inl i)
def pairLabel (i j : D.cover.I₀) : Fin D.size := D.enumeration (.inr (.inl (i,j)))
def tripleLabel (i j k : D.cover.I₀) : Fin D.size := D.enumeration (.inr (.inr (i,j,k)))

@[simp] theorem chartLabel_readback (i : D.cover.I₀) :
    (D.W (D.chartLabel i)).1 = (D.chartOpen i).1 := D.chart_readback i

@[simp] theorem pairLabel_readback (i j : D.cover.I₀) :
    (D.W (D.pairLabel i j)).1 = (D.chartOpen i).1 ⊓ (D.chartOpen j).1 :=
  D.pair_readback i j

@[simp] theorem tripleLabel_readback (i j k : D.cover.I₀) :
    (D.W (D.tripleLabel i j k)).1 =
      ((D.chartOpen i).1 ⊓ (D.chartOpen j).1) ⊓ (D.chartOpen k).1 :=
  D.triple_readback i j k

/-- The triple label is exactly the pair-of-overlaps open used in gluing. -/
theorem tripleLabel_gluing_readback (i j k : D.cover.I₀) :
    (D.W (D.tripleLabel i j k)).1 =
      ((D.chartOpen i).1 ⊓ (D.chartOpen j).1) ⊓
        ((D.chartOpen i).1 ⊓ (D.chartOpen k).1) := by
  rw [D.tripleLabel_readback]
  simp only [inf_assoc, inf_left_comm, inf_left_idem]

/-- The enumerated family still covers the original scheme: the original
charts form a subfamily, regardless of repeated intersection opens. -/
theorem W_iSup : (⨆ n, (D.W n).1) = ⊤ := by
  apply le_antisymm le_top
  rw [← D.chartOpen_iSup]
  refine iSup_le fun i => ?_
  rw [← D.chartLabel_readback i]
  exact le_iSup (fun n => (D.W n).1) (D.chartLabel i)

theorem chartLabel_cover_readback (i : D.cover.I₀) :
    (D.W (D.chartLabel i)).1 = (D.cover.f i).opensRange :=
  (D.chartLabel_readback i).trans (D.chartOpen_eq_cover i)

end OriginalActualAtlasFiniteLabels

/-- A finite actual chart/overlap label family obtained from the checked
arbitrary-dimensional abelian atlas, with one finite enumeration. -/
theorem nonempty_originalActualAtlasFiniteLabels
    (A : AbelianSchemeCore (Spec (.of R))) : Nonempty (OriginalActualAtlasFiniteLabels A) := by
  classical
  obtain ⟨𝒰,U,hfin,hU,hcover,hpair,htriple,hFP,hpairFP,htripleFP⟩ :=
    A.exists_arbitraryDimension_finitePresentation_affine_atlas
  letI : Finite 𝒰.I₀ := hfin
  let I := 𝒰.I₀ ⊕ ((𝒰.I₀ × 𝒰.I₀) ⊕ (𝒰.I₀ × 𝒰.I₀ × 𝒰.I₀))
  letI : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let V : I → A.carrier.affineOpens := fun l =>
    match l with
    | .inl i => U i
    | .inr (.inl (i,j)) => ⟨(U i).1 ⊓ (U j).1,hpair i j⟩
    | .inr (.inr (i,j,k)) => ⟨((U i).1 ⊓ (U j).1) ⊓ (U k).1,htriple i j k⟩
  refine ⟨{
    cover := 𝒰
    chartOpen := U
    finite_chartIndex := hfin
    chartOpen_eq_cover := hU
    chartOpen_iSup := hcover
    size := Fintype.card I
    enumeration := e
    W := fun n => V (e.symm n)
    chart_readback := ?_
    pair_readback := ?_
    triple_readback := ?_
    sections_finitePresentation := ?_ }⟩
  · intro i
    change (V (e.symm (e (.inl i)))).1 = _
    rw [e.symm_apply_apply]
  · intro i j
    change (V (e.symm (e (.inr (.inl (i,j)))))).1 = _
    rw [e.symm_apply_apply]
  · intro i j k
    change (V (e.symm (e (.inr (.inr (i,j,k)))))).1 = _
    rw [e.symm_apply_apply]
  · intro n
    change letI := A.hom.sectionsAlgebra (V (e.symm n)).1
      Algebra.FinitePresentation R Γ(A.carrier,(V (e.symm n)).1)
    rcases e.symm n with i | (⟨i,j⟩ | ⟨i,j,k⟩)
    · exact hFP i
    · exact hpairFP i j
    · exact htripleFP i j k

/-- Chosen actual finite atlas labels; all labels use the single enumeration
stored in this same object. -/
def originalActualAtlasFiniteLabels (A : AbelianSchemeCore (Spec (.of R))) :
    OriginalActualAtlasFiniteLabels A :=
  Classical.choice (nonempty_originalActualAtlasFiniteLabels A)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.nonempty_originalActualAtlasFiniteLabels
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualAtlasFiniteLabels.tripleLabel_gluing_readback
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualAtlasFiniteLabels.W_iSup
