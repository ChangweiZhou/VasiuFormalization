import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeBasisDisjoint
import RequestProject.Crystalline.DrinfeldSectionArithmetic
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Actual complements of the first cyclic orbit and its second-generator coset.
No quotient or isogeny is assumed or constructed in this first component. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable (n : ℕ) [NeZero n] [Etale (G.torsion n).hom]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)

def cyclicCosetSection (b a : ZMod n) : Spec (CommRingCat.of R) ⟶ G.carrier :=
  G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 _) P Q
    (DrinfeldIndex.pairEquiv (a,b))

@[reassoc] theorem cyclicCosetSection_over (b a : ZMod n) :
    G.cyclicCosetSection n P Q b a ≫ G.hom = 𝟙 _ :=
  G.toAnthropicRelativeGroupLaw.basisTupleOver_over n (𝟙 _) P Q _

theorem cyclicCosetSection_isClosedImmersion (b a : ZMod n) :
    IsClosedImmersion (G.cyclicCosetSection n P Q b a) := by
  haveI : IsClosedImmersion (G.cyclicCosetSection n P Q b a ≫ G.hom) := by
    rw [G.cyclicCosetSection_over]
    infer_instance
  exact IsClosedImmersion.of_comp _ G.hom

def cyclicCosetRange (b : ZMod n) : Set G.carrier :=
  ⋃ a : ZMod n, Set.range (G.cyclicCosetSection n P Q b a)

theorem cyclicCosetRange_isClosed (b : ZMod n) :
    IsClosed (G.cyclicCosetRange n P Q b) := by
  apply isClosed_iUnion_of_finite
  intro a
  letI := G.cyclicCosetSection_isClosedImmersion n P Q b a
  exact (G.cyclicCosetSection n P Q b a).isClosedEmbedding.isClosed_range

def cyclicCosetComplement (b : ZMod n) : G.carrier.Opens :=
  ⟨(G.cyclicCosetRange n P Q b)ᶜ,
    (G.cyclicCosetRange_isClosed n P Q b).isOpen_compl⟩

theorem cyclicCosetRange_disjoint
    (hb : G.IsDrinfeldBasisOver n (𝟙 _) P Q)
    {b c : ZMod n} (hbc : b ≠ c) :
    Disjoint (G.cyclicCosetRange n P Q b) (G.cyclicCosetRange n P Q c) := by
  apply Set.disjoint_iff_forall_ne.mpr
  intro x hx y hy hxy
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
  obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hy
  have hidx : DrinfeldIndex.pairEquiv (a,b) ≠ DrinfeldIndex.pairEquiv (d,c) := by
    intro h
    exact hbc (congrArg Prod.snd (DrinfeldIndex.pairEquiv.injective h))
  exact Set.disjoint_iff_forall_ne.mp (hb.section_ranges_disjoint G hidx) ha hd hxy

theorem cyclicCosetComplements_cover
    (hb : G.IsDrinfeldBasisOver n (𝟙 _) P Q) (hn : 2 ≤ n) :
    G.cyclicCosetComplement n P Q 0 ⊔ G.cyclicCosetComplement n P Q 1 = ⊤ := by
  letI : Fact (1 < n) := ⟨hn⟩
  have hd := G.cyclicCosetRange_disjoint n P Q hb (zero_ne_one : (0 : ZMod n) ≠ 1)
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro x
  change (x ∈ (G.cyclicCosetRange n P Q 0)ᶜ ∪
    (G.cyclicCosetRange n P Q 1)ᶜ) ↔ x ∈ Set.univ
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
  by_cases h : x ∈ G.cyclicCosetRange n P Q 0
  · exact Or.inr (fun h' => Set.disjoint_left.mp hd h h')
  · exact Or.inl h

#print axioms cyclicCosetRange_disjoint
#print axioms cyclicCosetComplements_cover
end VasiuICM.CommGroupSchemeOver
