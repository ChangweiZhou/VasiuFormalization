import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Gluing

/-! An actual kernel graph isomorphism gives a scheme-theoretic open cover
on which two maps in the same quotient fibre differ by a specified
translation. This is an arbitrary-test construction, not a statement only
about geometric points. The graph isomorphism remains an explicit input
until the actual global cyclic-quotient producer is installed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {X Y T : Scheme} (q : X ⟶ Y) {I : Type}
variable (a : I → (X ⟶ X)) (l : I → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable (hs : ∀ i, l i ≫ pullback.snd q q = a i)
variable [IsIso (Sigma.desc l)]

def kernelRelationGraphOpenCover : (pullback q q).OpenCover :=
  (sigmaOpenCover (fun _ : I => X)).pushforwardIso (Sigma.desc l)

def kernelRelationTranslationOpenCover (f g : T ⟶ X) (h : f ≫ q = g ≫ q) : T.OpenCover :=
  (kernelRelationGraphOpenCover q l).pullback₁ (pullback.lift f g h)

def kernelRelationTranslationLocalMap (f g : T ⟶ X) (h : f ≫ q = g ≫ q) (i : I) :
    (kernelRelationTranslationOpenCover q l f g h).X i ⟶ X :=
  (kernelRelationGraphOpenCover q l).pullbackHom (pullback.lift f g h) i

include hf in
@[reassoc] theorem kernelRelationTranslationOpenCover_fst
    (f g : T ⟶ X) (h : f ≫ q = g ≫ q) (i : I) :
    (kernelRelationTranslationOpenCover q l f g h).f i ≫ f =
      kernelRelationTranslationLocalMap q l f g h i := by
  have hc := congrArg (fun k => k ≫ pullback.fst q q)
    ((kernelRelationGraphOpenCover q l).pullbackHom_map (pullback.lift f g h) i)
  simpa [kernelRelationTranslationOpenCover,kernelRelationTranslationLocalMap,
    kernelRelationGraphOpenCover,Category.assoc,hf] using hc.symm

include hs in
@[reassoc] theorem kernelRelationTranslationOpenCover_snd
    (f g : T ⟶ X) (h : f ≫ q = g ≫ q) (i : I) :
    (kernelRelationTranslationOpenCover q l f g h).f i ≫ g =
      kernelRelationTranslationLocalMap q l f g h i ≫ a i := by
  have hc := congrArg (fun k => k ≫ pullback.snd q q)
    ((kernelRelationGraphOpenCover q l).pullbackHom_map (pullback.lift f g h) i)
  simpa [kernelRelationTranslationOpenCover,kernelRelationTranslationLocalMap,
    kernelRelationGraphOpenCover,Category.assoc,hs] using hc.symm

end VasiuICM
#print axioms VasiuICM.kernelRelationTranslationOpenCover_fst
#print axioms VasiuICM.kernelRelationTranslationOpenCover_snd
