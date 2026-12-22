import RequestProject.Vasiu.PolynomialCoordinatesToProjNaturality

/-! Genuine chart-map agreement on a common source, derived from actual
coefficient restriction and unit coordinate rescaling. This is the input
for native open-cover gluing, not an assumed equality of scheme maps. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {R : Type u} [CommRing R]

theorem polynomialCoordinatesToProj_commonPullback_rescale
    {X Y Z : Scheme.{max u v}} (g : Z ⟶ X) (h : Z ⟶ Y)
    (ρX : R →+* Γ(X,⊤)) (ρY : R →+* Γ(Y,⊤))
    (a : σ → Γ(X,⊤)) (b : σ → Γ(Y,⊤)) (ha) (hb)
    (hρ : g.appTop.hom.comp ρX = h.appTop.hom.comp ρY)
    (j : σ) (haj : IsUnit (g.appTop (a j))) (hbj : IsUnit (h.appTop (b j)))
    (c : Γ(Z,⊤)) (hba : ∀ i, h.appTop (b i) = c * g.appTop (a i)) :
    g ≫ polynomialCoordinatesToProj X ρX a ha =
      h ≫ polynomialCoordinatesToProj Y ρY b hb := by
  let ρ := g.appTop.hom.comp ρX
  let a' : σ → Γ(Z,⊤) := fun i => g.appTop (a i)
  let b' : σ → Γ(Z,⊤) := fun i => h.appTop (b i)
  have hea : g.appTop.hom.comp (MvPolynomial.eval₂Hom ρX a) =
      MvPolynomial.eval₂Hom ρ a' := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_C,ρ]
    · intro i
      simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X',a']
  have heb : h.appTop.hom.comp (MvPolynomial.eval₂Hom ρY b) =
      MvPolynomial.eval₂Hom ρ b' := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply,MvPolynomial.eval₂Hom_C,ρ] using!
        (RingHom.congr_fun hρ r).symm
    · intro i
      simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X',b']
  have ha' : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ R)).toIdeal.map
      (MvPolynomial.eval₂Hom ρ a') = ⊤ := by
    rw [← hea]
    exact Proj.map_irrelevant_comp_appTop_eq_top _ g _ ha
  have hb' : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ R)).toIdeal.map
      (MvPolynomial.eval₂Hom ρ b') = ⊤ := by
    rw [← heb]
    exact Proj.map_irrelevant_comp_appTop_eq_top _ h _ hb
  rw [polynomialCoordinatesToProj_naturality g ρX ρ a a' ha ha' rfl (fun _ => rfl),
    polynomialCoordinatesToProj_naturality h ρY ρ b b' hb hb' hρ.symm (fun _ => rfl)]
  exact polynomialCoordinatesToProj_rescale Z ρ a' b' ha' hb' j haj hbj c hba

end VasiuICM
#print axioms VasiuICM.polynomialCoordinatesToProj_commonPullback_rescale
