import RequestProject.Vasiu.OriginalStalkScalarTower
import RequestProject.Vasiu.KaehlerMapComposition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal original differential sections map to the original point's
algebraic Kaehler differentials with the original structural K action.
No global frame, unit, or completion is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

variable {K : Type u} [Field K] {X : Scheme.{u}}

def originalAffineStalkDifferential (f : X ⟶ Spec (.of K))
    (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    letI := f.sectionsAlgebra U
    letI := X.presheaf.algebra_section_stalk ⟨x,hx⟩
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
    letI := originalSection_stalk_tower f U hU x hx
    Γ(f.kaehler,U) →ₗ[Γ(X,U)] Ω[(X.presheaf.stalk x)⁄K] := by
  letI := f.sectionsAlgebra U
  letI := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
  letI := originalSection_stalk_tower f U hU x hx
  exact (KaehlerDifferential.map K K Γ(X,U) (X.presheaf.stalk x)).comp
    (affineKaehlerSectionsEquiv f U hU).symm.toLinearMap

theorem originalAffineStalkDifferential_restrict (f : X ⟶ Spec (.of K))
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (x : X) (hx : x ∈ V) (s : Γ(f.kaehler,U)) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
    originalAffineStalkDifferential f V hV x hx
      (f.kaehler.presheaf.map (homOfLE h).op s) =
        originalAffineStalkDifferential f U hU x (h hx) s := by
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra V
  letI : Algebra Γ(X,U) Γ(X,V) :=
    (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI := X.presheaf.algebra_section_stalk ⟨x,h hx⟩
  letI := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
  letI := originalSection_stalk_tower f U hU x (h hx)
  letI := originalSection_stalk_tower f V hV x hx
  letI : IsScalarTower K Γ(X,U) Γ(X,V) := by
    refine IsScalarTower.of_algebraMap_eq fun k => ?_
    have hn := congrArg (fun φ => φ.hom k)
      (f.constToPresheaf.naturality (homOfLE h).op)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hn
    exact hn
  letI : IsScalarTower Γ(X,U) Γ(X,V) (X.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    change X.presheaf.germ U x (h hx) a =
      X.presheaf.germ V x hx (X.presheaf.map (homOfLE h).op a)
    exact (X.presheaf.germ_res_apply (homOfLE h) x hx a).symm
  change KaehlerDifferential.map K K Γ(X,V) (X.presheaf.stalk x)
      ((affineKaehlerSectionsEquiv f V hV).symm
        (f.kaehler.presheaf.map (homOfLE h).op s)) =
    KaehlerDifferential.map K K Γ(X,U) (X.presheaf.stalk x)
      ((affineKaehlerSectionsEquiv f U hU).symm s)
  rw [affineKaehlerSectionsEquiv_symm_res f U V hU hV h]
  exact kaehlerMap_comp K Γ(X,U) Γ(X,V) (X.presheaf.stalk x) _

/-- The SAME supplied original global differential, not a reselected frame. -/
def originalGlobalStalkDifferential (f : X ⟶ Spec (.of K))
    (ω : Γ(f.kaehler,⊤)) (U : X.Opens) (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
    Ω[(X.presheaf.stalk x)⁄K] :=
  originalAffineStalkDifferential f U hU x hx
    (f.kaehler.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ω)

end VasiuICM
#print axioms VasiuICM.originalAffineStalkDifferential_restrict
#print axioms VasiuICM.originalGlobalStalkDifferential
