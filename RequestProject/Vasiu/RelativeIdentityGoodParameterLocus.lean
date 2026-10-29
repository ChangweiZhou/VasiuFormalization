import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The closed good-parameter locus for an actual relative identity section.
The definition uses the inverse image of the closed identity RANGE, not the
raw topological equalizer of scheme morphisms. No nilpotent detection or
scheme equality follows from this closedness statement alone. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- Parameters whose whole fibre maps into the actual identity range. -/
def relativeIdentityGoodParameterLocus
    {X Y Z T : Scheme.{u}} (p : X ⟶ Y) (f : X ⟶ Z) (e : T ⟶ Z) : Set Y :=
  {y | ∀ x : X, p x = y → f x ∈ Set.range e}

theorem relativeIdentityGoodParameterLocus_eq_compl_image
    {X Y Z T : Scheme.{u}} (p : X ⟶ Y) (f : X ⟶ Z) (e : T ⟶ Z) :
    relativeIdentityGoodParameterLocus p f e = (p '' (f ⁻¹' Set.range e)ᶜ)ᶜ := by
  classical
  ext y
  constructor
  · intro hy hbad
    obtain ⟨x,hx,hxy⟩ := hbad
    exact hx (hy x hxy)
  · intro hy x hxy
    by_contra hx
    exact hy ⟨x,hx,hxy⟩

/-- Flat, locally finitely presented projection makes the good locus closed. -/
theorem relativeIdentityGoodParameterLocus_isClosed
    {X Y Z T : Scheme.{u}} (p : X ⟶ Y) [Flat p] [LocallyOfFinitePresentation p]
    (f : X ⟶ Z) (e : T ⟶ Z) [IsClosedImmersion e] :
    IsClosed (relativeIdentityGoodParameterLocus p f e) := by
  rw [relativeIdentityGoodParameterLocus_eq_compl_image]
  exact (p.isOpenMap _
    ((e.isClosedEmbedding.isClosed_range.preimage f.continuous).isOpen_compl)).isClosed_compl

/-- Over-base compatibility identifies range membership with the prescribed
identity point, without confusing residue-field maps with underlying points. -/
theorem mem_relativeIdentityGoodParameterLocus_iff
    {X Y Z T : Scheme.{u}} (p : X ⟶ Y) (f : X ⟶ Z) (e : T ⟶ Z)
    (q : Z ⟶ T) (b : Y ⟶ T) (he : e ≫ q = 𝟙 T) (hf : f ≫ q = p ≫ b)
    (y : Y) :
    y ∈ relativeIdentityGoodParameterLocus p f e ↔
      ∀ x : X, p x = y → f x = e (b y) := by
  constructor
  · intro hy x hxy
    obtain ⟨t,ht⟩ := hy x hxy
    have hqt : q (e t) = t := congrArg (fun k : T ⟶ T => k t) he
    have hqx : q (f x) = b (p x) := congrArg (fun k : X ⟶ T => k x) hf
    have htbase : t = b y := by
      rw [← hqt,ht,hqx,hxy]
    exact ht.symm.trans (congrArg e htbase)
  · intro hy x hxy
    exact ⟨b y,(hy x hxy).symm⟩

end VasiuICM
#print axioms VasiuICM.relativeIdentityGoodParameterLocus_eq_compl_image
#print axioms VasiuICM.relativeIdentityGoodParameterLocus_isClosed
#print axioms VasiuICM.mem_relativeIdentityGoodParameterLocus_iff
