import RequestProject.Reuse.AnthropicKaehlerModule
import RequestProject.Vasiu.CoefficientCompletedFamilyPowerScalarReadback
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] (a : Ideal R)

theorem adicCompletion_eval_eq_of_coordinate (n : ℕ) (r : AdicCompletion a R)
    (c : R) (hc : r.val n = Submodule.Quotient.mk c) :
    AdicCompletion.evalₐ a n r = Ideal.Quotient.mk (a^n) c := by
  have hs : (a^n • (⊤ : Ideal R)) = a^n := by ext x; simp
  change (Ideal.quotientEquivAlgOfEq R hs) (r.val n) = _
  rw [hc]
  rfl

theorem coefficientPowerFamily_original_scalar {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (n : ℕ) :
    letI := p.sectionsAlgebra ⊤
    ∀ c : R,
      (pullback.fst p (idealPowerCoefficientStructure a n)).appTop.hom
        (algebraMap R Γ(X,⊤) c) =
      (pullback.snd p (idealPowerCoefficientStructure a n)).appTop.hom
        ((Scheme.ΓSpecIso (.of (R ⧸ a^(n+1)))).inv.hom
          (Ideal.Quotient.mk (a^(n+1)) c)) := by
  letI := p.sectionsAlgebra ⊤
  intro c
  change (pullback.fst p (idealPowerCoefficientStructure a n)).appTop.hom
    ((p.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of R)).inv.hom c)) = _
  have hpTop : p.appLE ⊤ ⊤ le_top = p.appTop := p.appLE_eq_app
  rw [hpTop]
  have hp := congrArg (fun f => f.appTop)
    (pullback.condition (f := p) (g := idealPowerCoefficientStructure a n))
  try dsimp only at hp
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at hp
  have hs := (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Ideal.Quotient.mk (a^(n+1))))) c).symm
  exact (ConcreteCategory.congr_hom hp ((Scheme.ΓSpecIso (.of R)).inv.hom c)).trans
    (congrArg (pullback.snd p (idealPowerCoefficientStructure a n)).appTop.hom hs)

end VasiuICM
#print axioms VasiuICM.adicCompletion_eval_eq_of_coordinate
#print axioms VasiuICM.coefficientPowerFamily_original_scalar
