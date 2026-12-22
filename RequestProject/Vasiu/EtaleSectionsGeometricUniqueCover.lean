import RequestProject.Vasiu.SurjectiveOfAlgebraicClosedAffineSpecializations
import RequestProject.Vasiu.EtaleFibreGraphOpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Limits

/-! Unique geometric labels for actual sections of an étale morphism give an
actual coproduct isomorphism. Disjointness is proved through genuine scheme
pullbacks, and coverage through algebraic closures of all residue fields.
Thus the conclusion retains nilpotents; it is not a point-set substitution. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {A : Type u} [CommRing A] {X Z : Scheme.{u}}
  (p : Z ⟶ X) [Etale p] (t : X ⟶ Spec (CommRingCat.of A))
  {ι : Type} (a : ι → (X ⟶ Z)) (ha : ∀i,a i ≫ p=𝟙 X)
  (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra A K],
    ∀ u : Spec (CommRingCat.of K) ⟶ X,
      u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap A K)) →
      ∀ v : Spec (CommRingCat.of K) ⟶ Z, v ≫ p=u → ∃! i, u ≫ a i=v)

include ha h in
theorem etaleSections_geometricUnique_disjoint :
    Pairwise fun i j => Disjoint (Set.range (a i)) (Set.range (a j)) := by
  intro i j hne
  rw [Set.disjoint_left]
  rintro z ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨w,hw1,hw2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := a i) (g := a j) x y (hx.trans hy.symm)
  let V : Scheme.{u} := pullback (a i) (a j)
  let k := V.residueField w
  let K := AlgebraicClosure k
  let q : Spec (CommRingCat.of K) ⟶ V :=
    Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ V.fromSpecResidueField w
  let u := q ≫ pullback.fst (a i) (a j)
  have huv : q ≫ pullback.snd (a i) (a j) = u := by
    have hh := congrArg (fun f => q ≫ f ≫ p) (pullback.condition (f := a i) (g := a j))
    simpa only [Category.assoc,ha i,ha j,Category.comp_id] using! hh.symm
  have he : u ≫ a i = u ≫ a j := by
    dsimp only [u]
    rw [Category.assoc,pullback.condition,← Category.assoc,huv]
  let ρ : A →+* K := (Spec.preimage (u ≫ t)).hom
  letI : Algebra A K := ρ.toAlgebra
  have hu : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap A K)) := by
    change u ≫ t = Spec.map (Spec.preimage (u ≫ t))
    exact (Spec.map_preimage _).symm
  obtain ⟨c,hc,hunique⟩ := h K u hu (u ≫ a i) (by rw [Category.assoc,ha i,Category.comp_id])
  exact hne ((hunique i rfl).trans (hunique j he.symm).symm)

include ha h in
theorem etaleSections_geometricUnique_isIso : IsIso (Sigma.desc a) := by
  letI : ∀i,IsOpenImmersion (a i) := fun i => by
    letI : Mono (a i) := mono_of_mono_fac (ha i)
    letI : Etale (a i ≫ p) := by rw [ha i]; infer_instance
    letI : Etale (a i) := Etale.of_comp (a i) p
    exact IsOpenImmersion.of_flat_of_mono (a i)
  letI : IsOpenImmersion (Sigma.desc a) :=
    isOpenImmersion_sigmaDesc _ _ (etaleSections_geometricUnique_disjoint p t a ha h)
  letI : Surjective (Sigma.desc a) :=
    surjective_of_algClosed_relativeSpecializations (Sigma.desc a) (p ≫ t) (by
      intro K _ _ _ v hv
      obtain ⟨i,hi,_⟩ := h K (v ≫ p) (by simpa only [Category.assoc] using! hv) v rfl
      refine ⟨(v ≫ p) ≫ Sigma.ι (fun _ : ι => X) i,?_⟩
      rw [Category.assoc,Sigma.ι_desc]
      exact hi)
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance,inferInstance⟩

end VasiuICM
#print axioms VasiuICM.etaleSections_geometricUnique_disjoint
#print axioms VasiuICM.etaleSections_geometricUnique_isIso
