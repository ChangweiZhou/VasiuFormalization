import RequestProject.Vasiu.FiniteGeometricFieldSchemePoints
import RequestProject.Crystalline.EtaleGraphProductDisjoint
import Mathlib.AlgebraicGeometry.Limits

/-! A finite étale geometric-field scheme is recovered from its actual labeled
sections when those sections are bijective. Closed-point existence and section
uniqueness are used explicitly; no cardinality or torsion-rank premise occurs. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM

 theorem finiteGeometricField_labels_isIso
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsFinite f] [Etale f]
    {ι : Type} (l : ι → (Spec (.of K) ⟶ X))
    (hl : ∀ i, l i ≫ f = 𝟙 _)
    (hinj : Function.Injective l)
    (hspan : ∀ p : Spec (.of K) ⟶ X, p ≫ f = 𝟙 _ → ∃ i, l i = p) :
    IsIso (Sigma.desc l) := by
  letI : ∀ i, IsOpenImmersion (l i) := fun i => by
    letI : Mono (l i) := mono_of_mono_fac (hl i)
    letI : Etale (l i ≫ f) := by rw [hl i]; infer_instance
    letI : Etale (l i) := Etale.of_comp (l i) f
    exact IsOpenImmersion.of_flat_of_mono (l i)
  have hd : Pairwise fun i j => Disjoint (Set.range (l i)) (Set.range (l j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    have hb' : b = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    subst a
    subst b
    exact hij (hinj (geometricFieldScheme_section_ext f (l i) (l j)
      (hl i) (hl j) (ha.trans hb.symm)))
  letI : IsOpenImmersion (Sigma.desc l) := isOpenImmersion_sigmaDesc _ _ hd
  letI : Surjective (Sigma.desc l) := ⟨by
    intro x
    obtain ⟨p, hp, hx⟩ := finiteGeometricFieldScheme_exists_section_at f x
    obtain ⟨i, hi⟩ := hspan p hp
    refine ⟨(Sigma.ι (fun _ : ι => Spec (.of K)) i) (IsLocalRing.closedPoint K), ?_⟩
    change (Sigma.ι (fun _ : ι => Spec (.of K)) i ≫ Sigma.desc l)
      (IsLocalRing.closedPoint K) = x
    rw [Sigma.ι_desc, hi]
    exact hx⟩
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩

end VasiuICM
#print axioms VasiuICM.finiteGeometricField_labels_isIso
