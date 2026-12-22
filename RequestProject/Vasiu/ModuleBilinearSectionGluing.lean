import RequestProject.Vasiu.ModuleCoverHomGluing
import Mathlib.LinearAlgebra.BilinearMap

/-! Bilinear SECTION gluing. The two inputs are restricted independently;
only the target sheaf is glued. No tensor-sheaf identification or linear-domain
Hom gluing is assumed. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace VasiuICM
open ModuleLocalGlue

structure LocalBilinearMap {X : Scheme.{u}} (M N P : X.Modules) (U : X.Opens) where
  app (W : X.Opens) (hW : W ≤ U) :
    Γ(M,W) →ₗ[Γ(X,W)] Γ(N,W) →ₗ[Γ(X,W)] Γ(P,W)
  naturality {A B : X.Opens} (hAB : A ≤ B) (hBU : B ≤ U)
      (s : Γ(M,B)) (t : Γ(N,B)) :
    P.presheaf.map (homOfLE hAB).op (app B hBU s t) =
      app A (hAB.trans hBU) (M.presheaf.map (homOfLE hAB).op s)
        (N.presheaf.map (homOfLE hAB).op t)

namespace ModuleBilinearGlue
variable {X : Scheme.{u}} {M N P : X.Modules} {ι : Type v}
  (U : ι → X.Opens) (hcover : iSup U = ⊤)
  (f : ∀ i, LocalBilinearMap M N P (U i))
  (hcompat : ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j)
    (s : Γ(M,W)) (t : Γ(N,W)), (f i).app W hi s t = (f j).app W hj s t)

include hcover hcompat in
lemma exists_glueSection (W : X.Opens) (s : Γ(M,W)) (t : Γ(N,W)) :
    ∃ z : Γ(P,W), ∀ i,
      P.presheaf.map (homOfLE (show W ⊓ U i ≤ W from inf_le_left)).op z =
        (f i).app (W ⊓ U i) inf_le_right
          (M.presheaf.map (homOfLE inf_le_left).op s)
          (N.presheaf.map (homOfLE inf_le_left).op t) := by
  let F : TopCat.Sheaf Ab X := ⟨P.presheaf,P.isSheaf⟩
  let Wi : ι → X.Opens := fun i => W ⊓ U i
  let z (i : ι) : Γ(P,Wi i) := (f i).app (Wi i) inf_le_right
    (M.presheaf.map (homOfLE inf_le_left).op s)
    (N.presheaf.map (homOfLE inf_le_left).op t)
  have hz : TopCat.Presheaf.IsCompatible F.1 Wi z := by
    intro i j
    change P.presheaf.map (homOfLE inf_le_left).op ((f i).app _ _ _ _) =
      P.presheaf.map (homOfLE inf_le_right).op ((f j).app _ _ _ _)
    rw [(f i).naturality,(f j).naturality]
    dsimp only [Wi]
    simp only [res_comp]
    exact hcompat i j ((W ⊓ U i) ⊓ (W ⊓ U j))
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) _ _
  obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' Wi W
    (fun i => homOfLE inf_le_left) (ModuleCoverGlue.cover_inter U hcover W) z hz
  exact ⟨a,ha⟩

def glueSection (W : X.Opens) (s : Γ(M,W)) (t : Γ(N,W)) : Γ(P,W) :=
  Classical.choose (exists_glueSection U hcover f hcompat W s t)

lemma glueSection_restrict (W : X.Opens) (s : Γ(M,W)) (t : Γ(N,W)) (i : ι) :
    P.presheaf.map (homOfLE (show W ⊓ U i ≤ W from inf_le_left)).op
      (glueSection U hcover f hcompat W s t) =
    (f i).app (W ⊓ U i) inf_le_right
      (M.presheaf.map (homOfLE inf_le_left).op s)
      (N.presheaf.map (homOfLE inf_le_left).op t) :=
  Classical.choose_spec (exists_glueSection U hcover f hcompat W s t) i

/-- Genuine Γ(X,W)-bilinearity, proved after target-sheaf gluing. -/
def glueBilinear (W : X.Opens) :
    Γ(M,W) →ₗ[Γ(X,W)] Γ(N,W) →ₗ[Γ(X,W)] Γ(P,W) where
  toFun s :=
    { toFun := glueSection U hcover f hcompat W s
      map_add' a b := by
        apply ModuleCoverGlue.section_ext U hcover W
        intro i
        simp only [glueSection_restrict,_root_.map_add]
      map_smul' r t := by
        apply ModuleCoverGlue.section_ext U hcover W
        intro i
        simp only [glueSection_restrict,P.map_smul,N.map_smul,
          _root_.map_smul,RingHom.id_apply] }
  map_add' a b := by
    apply LinearMap.ext
    intro t
    apply ModuleCoverGlue.section_ext U hcover W
    intro i
    change P.presheaf.map (homOfLE inf_le_left).op
        (glueSection U hcover f hcompat W (a+b) t) =
      P.presheaf.map (homOfLE inf_le_left).op
        (glueSection U hcover f hcompat W a t + glueSection U hcover f hcompat W b t)
    simp only [glueSection_restrict,_root_.map_add,LinearMap.add_apply]
  map_smul' r s := by
    apply LinearMap.ext
    intro t
    apply ModuleCoverGlue.section_ext U hcover W
    intro i
    change P.presheaf.map (homOfLE inf_le_left).op
        (glueSection U hcover f hcompat W (r • s) t) =
      P.presheaf.map (homOfLE inf_le_left).op
        (r • glueSection U hcover f hcompat W s t)
    simp only [glueSection_restrict,P.map_smul,M.map_smul,
      _root_.map_smul,LinearMap.smul_apply,RingHom.id_apply]

lemma glueSection_naturality {A B : X.Opens} (hAB : A ≤ B)
    (s : Γ(M,B)) (t : Γ(N,B)) :
    P.presheaf.map (homOfLE hAB).op (glueSection U hcover f hcompat B s t) =
      glueSection U hcover f hcompat A (M.presheaf.map (homOfLE hAB).op s)
        (N.presheaf.map (homOfLE hAB).op t) := by
  apply ModuleCoverGlue.section_ext U hcover A
  intro i
  have hn := congrArg (P.presheaf.map
    (homOfLE (show A ⊓ U i ≤ B ⊓ U i from inf_le_inf_right (U i) hAB)).op)
    (glueSection_restrict U hcover f hcompat B s t i)
  rw [(f i).naturality] at hn
  simp only [res_comp] at hn
  simpa only [glueSection_restrict,res_comp] using! hn

/-- On any subordinate open, the glued product is the actual local product. -/
lemma glueSection_of_le (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (s : Γ(M,W)) (t : Γ(N,W)) :
    glueSection U hcover f hcompat W s t = (f i).app W hW s t := by
  apply ModuleCoverGlue.section_ext U hcover W
  intro j
  rw [glueSection_restrict,(f i).naturality]
  exact hcompat j i _ inf_le_right (inf_le_left.trans hW) _ _

/-- Package the global-open products with their proven restriction law. -/
def gluedLocalBilinearMap : LocalBilinearMap M N P ⊤ where
  app W _ := glueBilinear U hcover f hcompat W
  naturality hAB _ s t := glueSection_naturality U hcover f hcompat hAB s t

end ModuleBilinearGlue
end VasiuICM
#print axioms VasiuICM.ModuleBilinearGlue.glueBilinear
#print axioms VasiuICM.ModuleBilinearGlue.gluedLocalBilinearMap
