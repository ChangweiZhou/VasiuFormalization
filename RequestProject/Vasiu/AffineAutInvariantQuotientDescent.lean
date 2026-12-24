import RequestProject.Vasiu.AffineAutInvariantQuotientGraphIso
import RequestProject.Verified.FpqcMorphismDescentGeneral

/-! The SAME affine scheme's produced invariant quotient has its universal
property against every scheme target. Actual finite étale surjectivity and
the actual inverse-labelled graph isomorphism imply the fpqc cocycle. No
separatedness/reducedness assumption on the target and no supplied quotient
package are used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {O : Type} [CommRing O] {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) [LocallyOfFinitePresentation p]
variable {G : Type} [Group G] [Finite G] (ρ : G →* Aut (Over.mk p))
variable (l : G → (X ⟶ pullback p p))
  (hlfst : ∀ g, l g ≫ pullback.fst p p = 𝟙 X)
  (hlsnd : ∀ g, l g ≫ pullback.snd p p = (ρ g).asIso.hom.left)

include hlfst hlsnd in
theorem affineAutInvariantQuotient_descent
    (hd : Pairwise (fun g h => Disjoint (Set.range (l g)) (Set.range (l h))))
    {Z : Scheme} (f : X ⟶ Z)
    (hf : ∀ g : G, (ρ g).asIso.hom.left ≫ f = f) :
    ∃! h : affineAutInvariantQuotient p ρ ⟶ Z,
      affineAutInvariantQuotientProjection p ρ ≫ h = f := by
  let q := affineAutInvariantQuotientProjection p ρ
  have hq := affineAutInvariantQuotientProjection_finiteEtale_surjective p ρ l hlfst hlsnd hd
  letI : IsFinite q := hq.1
  letI : Etale q := hq.2.1
  letI : Surjective q := hq.2.2
  letI : IsIso (Sigma.desc (affineAutInvariantQuotientGraph p ρ)) :=
    affineAutInvariantQuotientGraphs_isIso p ρ l hlfst hlsnd hd
  apply FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target q f
  apply (cancel_epi (Sigma.desc (affineAutInvariantQuotientGraph p ρ))).mp
  apply Sigma.hom_ext
  intro g
  dsimp only [q]
  simp only [← Category.assoc,Sigma.ι_desc,
    affineAutInvariantQuotientGraph_fst,affineAutInvariantQuotientGraph_snd,
    Category.id_comp,hf]

end VasiuICM
#print axioms VasiuICM.affineAutInvariantQuotient_descent
