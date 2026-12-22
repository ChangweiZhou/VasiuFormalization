import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Universal closedness descends through an actual finite jointly-surjective
family whose composites are universally closed. No coproduct properness or
base-change surjectivity is assumed: the latter is proved from Cartesian squares. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S : Scheme.{u}} {ι : Type v} [Fintype ι]
  (Z : ι → Scheme.{u}) (g : ∀ i, Z i ⟶ X) (p : X ⟶ S)

theorem scheme_isClosedMap_of_finite_jointlySurjective
    (hcover : ∀ x : X, ∃ i, ∃ z : Z i, g i z = x)
    (hclosed : ∀ i, IsClosedMap (g i ≫ p)) : IsClosedMap p := by
  intro C hC
  have he : p '' C = ⋃ i, (g i ≫ p) '' (g i ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,z,hz⟩ := hcover x
      refine Set.mem_iUnion.mpr ⟨i,z,?_,?_⟩
      · simpa only [Set.mem_preimage,hz] using! hx
      · change p (g i z) = p x
        rw [hz]
    · intro hy
      obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨g i z,hz,rfl⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun i => hclosed i _ (hC.preimage (g i).continuous)

theorem universallyClosed_of_finite_jointlySurjective
    (hcover : ∀ x : X, ∃ i, ∃ z : Z i, g i z = x)
    [∀ i, UniversallyClosed (g i ≫ p)] : UniversallyClosed p := by
  constructor
  intro X' S' iX iS p' H
  have hc (i : ι) : IsClosedMap (pullback.fst iX (g i) ≫ p') :=
    UniversallyClosed.universally_isClosedMap _ _ _
      ((IsPullback.of_hasPullback iX (g i)).paste_horiz H)
  apply scheme_isClosedMap_of_finite_jointlySurjective
    (fun i => pullback iX (g i)) (fun i => pullback.fst iX (g i)) p' _ hc
  intro x
  obtain ⟨i,z,hz⟩ := hcover (iX x)
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback iX (g i)) x z hz.symm
  exact ⟨i,w,hw⟩

/-- Separation and local finite type of the target structural morphism remain
explicit; only universal closedness is supplied by the finite proper family. -/
theorem isProper_of_finite_jointlySurjective
    (hcover : ∀ x : X, ∃ i, ∃ z : Z i, g i z = x)
    [IsSeparated p] [LocallyOfFiniteType p]
    [∀ i, IsProper (g i ≫ p)] : IsProper p := by
  letI : UniversallyClosed p := universallyClosed_of_finite_jointlySurjective Z g p hcover
  exact ⟨⟩

end VasiuICM
#print axioms VasiuICM.scheme_isClosedMap_of_finite_jointlySurjective
#print axioms VasiuICM.universallyClosed_of_finite_jointlySurjective
#print axioms VasiuICM.isProper_of_finite_jointlySurjective
