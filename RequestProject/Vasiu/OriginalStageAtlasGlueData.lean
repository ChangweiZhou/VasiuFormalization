import RequestProject.Vasiu.OriginalStageRestrictionSpec
import RequestProject.Vasiu.GlueTriplePullbackTransport
import Mathlib.AlgebraicGeometry.Gluing

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Native Scheme.GlueData for the SAME descended restriction functor.
The inputs are literal original chart/pair/triple labels, the produced open
immersions, and the produced intersection pushouts; no gluing conclusion
or arbitrarily chosen transition maps are premises. -/
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)
variable {J : Type u} (c : J → ι) (p : J → J → ι) (t : J → J → J → ι)
  (hp : ∀ i j, (U (p i j)).1 = (U (c i)).1 ⊓ (U (c j)).1)
  (ht : ∀ i j k, (U (t i j k)).1 = (U (p i j)).1 ⊓ (U (p i k)).1)

include hp in
private theorem stageAtlas_pair_left (i j : J) : (U (p i j)).1 ≤ (U (c i)).1 :=
  (hp i j).le.trans inf_le_left
include ht in
private theorem stageAtlas_triple_left (i j k : J) : (U (t i j k)).1 ≤ (U (p i j)).1 :=
  (ht i j k).le.trans inf_le_left
include ht in
private theorem stageAtlas_triple_right (i j k : J) : (U (t i j k)).1 ≤ (U (p i k)).1 :=
  (ht i j k).le.trans inf_le_right
include hp in
private theorem stageAtlas_pair_symm (i j : J) : (U (p i j)).1 = (U (p j i)).1 := by
  rw [hp,hp,inf_comm]
include hp ht in
private theorem stageAtlas_triple_cyclic (i j k : J) :
    (U (t i j k)).1 = (U (t j k i)).1 := by
  simp only [ht,hp]
  ext x
  change ((x ∈ (U (c i)).1 ∧ x ∈ (U (c j)).1) ∧
    (x ∈ (U (c i)).1 ∧ x ∈ (U (c k)).1)) ↔
    ((x ∈ (U (c j)).1 ∧ x ∈ (U (c k)).1) ∧
    (x ∈ (U (c j)).1 ∧ x ∈ (U (c i)).1))
  tauto

/-- Assemble native gluing, with every transition induced by the SAME F. -/
def stageAtlasGlueData
    (ho : ∀ i j, IsOpenImmersion
      (F.stageSpecRestriction (c i) (p i j) (stageAtlas_pair_left c p hp i j)))
    (hP : ∀ i j k, IsPushout
      (CommRingCat.ofHom (F.stageRestriction ⟨(c i,p i j),stageAtlas_pair_left c p hp i j⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(c i,p i k),stageAtlas_pair_left c p hp i k⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(p i j,t i j k),stageAtlas_triple_left p t ht i j k⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(p i k,t i j k),stageAtlas_triple_right p t ht i j k⟩).toRingHom)) :
    Scheme.GlueData := by
  let X (i : J) := F.stageSpec (c i)
  let V (i j : J) := F.stageSpec (p i j)
  let f (i j : J) : V i j ⟶ X i :=
    F.stageSpecRestriction (c i) (p i j) (stageAtlas_pair_left c p hp i j)
  let T (i j k : J) := F.stageSpec (t i j k)
  let a (i j k : J) : T i j k ⟶ V i j :=
    F.stageSpecRestriction (p i j) (t i j k) (stageAtlas_triple_left p t ht i j k)
  let b (i j k : J) : T i j k ⟶ V i k :=
    F.stageSpecRestriction (p i k) (t i j k) (stageAtlas_triple_right p t ht i j k)
  let H (i j k : J) : IsPullback (a i j k) (b i j k) (f i j) (f i k) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (hP i j k)
  let e (i j k : J) : T i j k ≅ T j k i :=
    F.stageSpecEqualOpenIso _ _ (stageAtlas_triple_cyclic c p t hp ht i j k)
  let transition (i j : J) : V i j ⟶ V j i :=
    (F.stageSpecEqualOpenIso _ _ (stageAtlas_pair_symm c p hp i j)).hom
  have he (i j k : J) : (e i j k).hom ≫ b j k i = a i j k ≫ transition i j := by
    simp only [e,b,a,transition,stageSpecEqualOpenIso_hom,stageSpecRestriction_comp]
  have hc (i j k : J) :
      (e i j k).hom ≫ (e j k i).hom ≫ (e k i j).hom = 𝟙 _ :=
    F.stageSpecEqualOpenIso_cycle _ _ _ _ _ _
  have hf_id (i : J) : IsIso (f i i) := by
    have hdiag : (U (p i i)).1 = (U (c i)).1 := by rw [hp,inf_idem]
    change IsIso (F.stageSpecEqualOpenIso (p i i) (c i) hdiag).hom
    infer_instance
  letI (i j : J) : IsOpenImmersion (f i j) := ho i j
  exact
    { J := J
      U := X
      V := fun ij => V ij.1 ij.2
      f := f
      f_id := hf_id
      t := transition
      t_id := fun i => by
        simp only [transition,stageSpecEqualOpenIso_hom,stageSpecRestriction_id]
        rfl
      t' := glueTriplePullbackMap X V f T a b H e
      t_fac := glueTriplePullbackMap_fac X V f T a b H e transition he
      cocycle := glueTriplePullbackMap_cocycle X V f T a b H e hc
      f_open := ho }

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageAtlasGlueData
