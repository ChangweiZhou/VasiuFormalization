/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Adapted from anthropics/fermats-last-theorem at commit
6e837e75355538c7f80bab5b956861e86c4eacc2:
P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.lean
P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_eq_of_isTorsionPoint_of_comp_eq.lean
Modified 2026-10-09: reused the existing affine-unit-neighborhood proof,
retained the local-ring chart argument, and added explicit restriction maps.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE,NOS_EXTRACTION.md}.
-/
import RequestProject.Reuse.AnthropicEtaleAffineUnitNeighborhood
import RequestProject.Reuse.AnthropicUnramifiedRigidity

/-!
# Invertible torsion is determined by specialization

The local base supplies an affine neighborhood containing the whole identity
section: every prime specializes to the closed point. Thus the established
square-zero calculation makes [n] formally unramified. Its clopen diagonal then
proves uniqueness of torsion sections over a connected test scheme.

The residue restriction map is proved injective. No generic point is extended
in this module, and no Néron model or good-reduction conclusion is claimed.
-/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open GoodReductionJacobian

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- Over a local base, a chart through the closed point of the identity
section contains the entire identity section. This discharges the affine
neighborhood hypothesis of the existing infinitesimal multiplication proof. -/
theorem formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
    [IsLocalRing R] (G : RelativeGroupLaw R f)
    (hcomm : G.IsCommutative) (n : ℕ) (hn : IsUnit (n : R)) :
    FormallyUnramified (G.schemeNsmul n) := by
  let pt : (Spec (CommRingCat.of R) : Scheme.{u}) := IsLocalRing.closedPoint R
  let j := A.affineCover.idx (G.kwUnitSection.base pt)
  let B₁ : CommRingCat.{u} := CommRingCat.of Γ(A.affineCover.X j, ⊤)
  haveI : IsAffine (A.affineCover.X j) := inferInstance
  let ι : Spec B₁ ⟶ A := (A.affineCover.X j).isoSpec.inv ≫ A.affineCover.f j
  haveI : IsOpenImmersion ι := inferInstance
  letI : Algebra R B₁ := (Spec.preimage (ι ≫ f)).hom.toAlgebra
  have hιf : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B₁)) :=
    (Spec.map_preimage (ι ≫ f)).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext rfl))
  have hιe : Set.range G.kwUnitSection.base ⊆ Set.range ι.base := by
    have hpt : G.kwUnitSection.base pt ∈ Set.range ι.base := by
      obtain ⟨q, hq⟩ := A.affineCover.covers (G.kwUnitSection.base pt)
      exact ⟨(A.affineCover.X j).isoSpec.hom.base q, by
        show (((A.affineCover.X j).isoSpec.hom ≫ (A.affineCover.X j).isoSpec.inv)
          ≫ A.affineCover.f j).base q = _
        rw [Iso.hom_inv_id, Category.id_comp]
        exact hq⟩
    have hopen : IsOpen (G.kwUnitSection.base ⁻¹' Set.range ι.base) :=
      ι.isOpenEmbedding.isOpen_range.preimage G.kwUnitSection.base.hom.continuous
    rintro _ ⟨p, rfl⟩
    exact (IsLocalRing.specializes_closedPoint p).mem_open hopen hpt
  exact G.formallyUnramified_schemeNsmul_of_isUnit_of_affineUnitNeighborhood
    hcomm B₁ ι hιf hιe n hn

/-- Two invertible torsion sections over a connected test scheme are equal
if their pullbacks along one nonempty test map are equal. -/
theorem eq_of_isTorsionPoint_of_comp_eq [IsLocalRing R]
    [IsSeparated f] [LocallyOfFiniteType f]
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative)
    (n : ℕ) (hn : IsUnit (n : R))
    {T : Scheme.{u}} [PreconnectedSpace T] (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t f)
    (hx : G.IsTorsionPoint t n x) (hy : G.IsTorsionPoint t n y)
    {Z : Scheme.{u}} [Nonempty Z] (p : Z ⟶ T)
    (hp : p ≫ x.1 = p ≫ y.1) : x = y := by
  haveI : FormallyUnramified (G.schemeNsmul n) :=
    G.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing hcomm n hn
  haveI : LocallyOfFiniteType (G.schemeNsmul n ≫ f) := by
    rw [G.schemeNsmul_over n]
    infer_instance
  haveI : LocallyOfFiniteType (G.schemeNsmul n) := locallyOfFiniteType_of_comp _ f
  haveI : IsSeparated (G.schemeNsmul n ≫ f) := by
    rw [G.schemeNsmul_over n]
    infer_instance
  haveI : IsSeparated (G.schemeNsmul n) := IsSeparated.of_comp _ f
  have hcoe : ∀ z : SchemeHomOver t f,
      (G.nsmul t n z).1 = z.1 ≫ G.schemeNsmul n := by
    intro z
    have hz : schemeHomOverComp z.1 z.2 (idPoint (f := f)) = z :=
      Subtype.ext (Category.comp_id z.1)
    have h := G.nsmul_natural f t z.1 z.2 n idPoint
    rw [hz] at h
    exact (congrArg Subtype.val h).symm
  apply Subtype.ext
  refine AlgebraicGeometry.eq_of_comp_eq_of_formallyUnramified_of_preconnectedSpace
    (G.schemeNsmul n) x.1 y.1 ?_ p hp
  rw [← hcoe x, ← hcoe y, hx, hy]

/-- The actual pullback map on torsion sections. -/
def torsionPointRestrict (G : RelativeGroupLaw R f)
    {T Z : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (p : Z ⟶ T) (n : ℕ) :
    {x : SchemeHomOver t f // G.IsTorsionPoint t n x} →
      {y : SchemeHomOver (p ≫ t) f // G.IsTorsionPoint (p ≫ t) n y} :=
  fun x => ⟨schemeHomOverComp p rfl x.1,
    G.isTorsionPoint_schemeHomOverComp t (p ≫ t) p rfl n x.2⟩

/-- Restriction of invertible torsion sections is injective under the exact
connectedness and nonemptiness hypotheses used in the specialization proof. -/
theorem torsionPointRestrict_injective [IsLocalRing R]
    [IsSeparated f] [LocallyOfFiniteType f]
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative)
    {T Z : Scheme.{u}} [PreconnectedSpace T] [Nonempty Z]
    (t : T ⟶ Spec (CommRingCat.of R)) (p : Z ⟶ T)
    (n : ℕ) (hn : IsUnit (n : R)) :
    Function.Injective (G.torsionPointRestrict t p n) := by
  intro x y h
  apply Subtype.ext
  exact G.eq_of_isTorsionPoint_of_comp_eq hcomm n hn t x.1 y.1 x.2 y.2 p
    (congrArg (fun z => z.1.1) h)

end GoodReductionJacobian.RelativeGroupLaw

namespace AnthropicLocalTorsionRigidity

/-- A common specialization point makes a topological space preconnected. -/
theorem preconnectedSpace_of_forall_specializes {α : Type*} [TopologicalSpace α]
    (c : α) (hc : ∀ x : α, x ⤳ c) : PreconnectedSpace α := by
  refine ⟨fun U V hU hV hUV hxU' hyV' => ?_⟩
  obtain ⟨x, -, hxU⟩ := hxU'
  obtain ⟨y, -, hyV⟩ := hyV'
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hxV : x ∉ V := fun hxV => by
    have : x ∈ Set.univ ∩ (U ∩ V) := ⟨Set.mem_univ x, hxU, hxV⟩
    rw [h] at this
    exact this
  have hyU : y ∉ U := fun hyU => by
    have : y ∈ Set.univ ∩ (U ∩ V) := ⟨Set.mem_univ y, hyU, hyV⟩
    rw [h] at this
    exact this
  have hcV : c ∈ Vᶜ := (hc x).mem_closed hV.isClosed_compl hxV
  have hcU : c ∈ Uᶜ := (hc y).mem_closed hU.isClosed_compl hyU
  rcases hUV (Set.mem_univ c) with hcU' | hcV'
  · exact hcU hcU'
  · exact hcV hcV'

theorem preconnectedSpace_spec_of_isLocalRing (O : Type u)
    [CommRing O] [IsLocalRing O] :
    PreconnectedSpace (Spec (CommRingCat.of O)) :=
  preconnectedSpace_of_forall_specializes (IsLocalRing.closedPoint O)
    (fun x => IsLocalRing.specializes_closedPoint x)

end AnthropicLocalTorsionRigidity

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- Reduction to the residue field is injective on actual invertible torsion
sections of a separated group scheme locally of finite type. -/
theorem torsionPointRestrict_residue_injective
    [IsSeparated f] [LocallyOfFiniteType f]
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative)
    (O : Type u) [CommRing O] [IsLocalRing O]
    (t : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (hn : IsUnit (n : R)) :
    Function.Injective (G.torsionPointRestrict t
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) n) := by
  letI : PreconnectedSpace (Spec (CommRingCat.of O)) :=
    AnthropicLocalTorsionRigidity.preconnectedSpace_spec_of_isLocalRing O
  letI : Nonempty (Spec (CommRingCat.of (IsLocalRing.ResidueField O)) : Scheme.{u}) :=
    ⟨IsLocalRing.closedPoint (IsLocalRing.ResidueField O)⟩
  exact G.torsionPointRestrict_injective hcomm t
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) n hn

end GoodReductionJacobian.RelativeGroupLaw

