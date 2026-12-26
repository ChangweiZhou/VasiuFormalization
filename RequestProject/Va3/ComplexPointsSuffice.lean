import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import RequestProject.Va3.Remark3214Assembly

/-!
# Points with values in one algebraically closed field suffice (step L4' of Va3 3.2.14)

Let `k` be a field, `σ : k → Ω` an embedding into an algebraically closed field (for Shimura
varieties: `E(G,X) ⊂ ℂ`), and `f : X → Y` a separated morphism of `k`-schemes locally of finite
type. If `f` is injective on `Ω`-points over `σ`, then `f` is universally injective.

Proof: otherwise the diagonal `X → X ×_Y X` (a closed immersion) misses a point; its complement
is open and nonempty in the Jacobson scheme `X ×_Y X`, so contains a closed point `w`. Its residue
field is finite over `k` (Zariski's lemma), so embeds into `Ω` over `σ`; this gives two `Ω`-points
of `X` over `σ` with the same image in `Y`, distinct because `w` is off the diagonal.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

theorem universallyInjective_of_injective_points {k Ω : Type u} [Field k] [Field Ω]
    [IsAlgClosed Ω] (σ : k →+* Ω) {X Y : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of k))
    (sY : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y) (hf : f ≫ sY = sX)
    [LocallyOfFiniteType sX] [IsSeparated f]
    (hinj : ∀ a b : Spec (CommRingCat.of Ω) ⟶ X,
      a ≫ sX = Spec.map (CommRingCat.ofHom σ) → b ≫ sX = Spec.map (CommRingCat.ofHom σ) →
      a ≫ f = b ≫ f → a = b) :
    UniversallyInjective f := by
  rw [UniversallyInjective.iff_diagonal]
  constructor
  by_contra hns
  have hLf : LocallyOfFiniteType f := by
    rw [← hf] at *; exact locallyOfFiniteType_of_comp f sY
  set P := pullback f f
  have hJX : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace sX
  have hJP : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace (pullback.fst f f)
  set R := Set.range (pullback.diagonal f)
  have hRc : IsClosed R := (pullback.diagonal f).isClosedEmbedding.isClosed_range
  obtain ⟨z, hz⟩ : ∃ z, z ∉ R := by
    by_contra h; push Not at h
    exact hns fun z => h z
  obtain ⟨w, hwR, hwc⟩ := nonempty_inter_closedPoints ⟨z, hz⟩ hRc.isOpen_compl.isLocallyClosed
  -- the residue field at `w` is finite over `k`
  set g : Spec (P.residueField w) ⟶ Spec (CommRingCat.of k) :=
    P.fromSpecResidueField w ≫ pullback.fst f f ≫ sX
  have hgf : LocallyOfFiniteType g := by
    have : LocallyOfFiniteType (P.fromSpecResidueField w) :=
      (isClosed_singleton_iff_locallyOfFiniteType (x := w)).mp hwc
    infer_instance
  have hgfin : IsFinite g := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr hgf
  set φ := Spec.preimage g
  have hφ : Spec.map φ = g := Spec.map_preimage g
  have hφfin : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp (hφ ▸ hgfin)
  letI : Algebra k (P.residueField w) := φ.hom.toAlgebra
  haveI : Module.Finite k (P.residueField w) := hφfin
  haveI : Algebra.IsAlgebraic k (P.residueField w) := Algebra.IsAlgebraic.of_finite k _
  letI : Algebra k Ω := σ.toAlgebra
  set τ : P.residueField w →ₐ[k] Ω := IsAlgClosed.lift
  set π : Spec (CommRingCat.of Ω) ⟶ P :=
    Spec.map (CommRingCat.ofHom (τ : P.residueField w →+* Ω)) ≫ P.fromSpecResidueField w
  have hσ : π ≫ pullback.fst f f ≫ sX = Spec.map (CommRingCat.ofHom σ) := by
    change Spec.map _ ≫ g = _
    rw [← hφ, ← Spec.map_comp]
    congr 1
    ext x
    exact τ.commutes x
  have hσ' : π ≫ pullback.snd f f ≫ sX = Spec.map (CommRingCat.ofHom σ) := by
    rw [← hσ, ← hf, pullback.condition_assoc]
  have hab := hinj (π ≫ pullback.fst f f) (π ≫ pullback.snd f f) (by simpa using hσ)
    (by simpa using hσ') (by simp [pullback.condition])
  have hπ : π = (π ≫ pullback.fst f f) ≫ pullback.diagonal f := by
    apply pullback.hom_ext <;> simp [hab]
  apply hwR
  obtain ⟨s⟩ : Nonempty (Spec (CommRingCat.of Ω)) := inferInstance
  refine ⟨(π ≫ pullback.fst f f) s, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← hπ]
  exact P.fromSpecResidueField_apply w _

/-- The tower form of Deligne 1.15 with hypothesis (b) only on `Ω`-points over a fixed
embedding `σ : k → Ω` (for Shimura varieties: complex points). -/
theorem exists_isClosedImmersion_of_tower_of_points {k Ω : Type u} [Field k] [Field Ω]
    [IsAlgClosed Ω] (σ : k →+* Ω) {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType sX] {ι : Type*} [Preorder ι] [Nonempty ι] (Y : ι → Scheme.{u})
    (sY : ∀ i, Y i ⟶ Spec (CommRingCat.of k)) [∀ i, IsSeparated (sY i)]
    (f : ∀ i, X ⟶ Y i) (hf : ∀ i, f i ≫ sY i = sX)
    [NoetherianSpace ↥(pullback sX sX)]
    (hdir : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j) (t : ∀ {i j : ι}, i ≤ j → (Y i ⟶ Y j))
    (ht : ∀ {i j : ι} (h : i ≤ j), f i ≫ t h = f j)
    [∀ i, IsFinite (f i)] [∀ i, FormallyUnramified (f i)]
    (hlim : ∀ a b : Spec (CommRingCat.of Ω) ⟶ X,
      a ≫ sX = Spec.map (CommRingCat.ofHom σ) → b ≫ sX = Spec.map (CommRingCat.ofHom σ) →
      (∀ i, a ≫ f i = b ≫ f i) → a = b) :
    ∃ i₀ : ι, IsClosedImmersion (f i₀) := by
  obtain ⟨i₀, hi₀⟩ := exists_level_identified_forall sX Y sY f hf hdir t ht
  refine ⟨i₀, ?_⟩
  have : UniversallyInjective (f i₀) :=
    universallyInjective_of_injective_points σ sX (sY i₀) (f i₀) (hf i₀)
      fun a b ha hb hab => hlim a b ha hb (hi₀ Ω a b hab)
  exact isClosedImmersion_of_isFinite_of_formallyUnramified_of_universallyInjective _

end VasiuICM.Va3
