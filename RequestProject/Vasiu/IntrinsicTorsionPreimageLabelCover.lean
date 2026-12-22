import RequestProject.Crystalline.IntrinsicDrinfeldBasisSplit
import Mathlib.AlgebraicGeometry.Limits

/-! Pulling back the actual full-basis splitting gives a genuine open cover
of any source mapping to the intrinsic torsion scheme. Every restricted map
is its literal upper-level label, not merely a field-valued point. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]

 theorem IsDrinfeldBasisOver.exists_torsionPreimage_label_cover
    (n : ℕ) [Etale (G.torsion n).hom]
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
    (h : G.IsDrinfeldBasisOver n (𝟙 (Spec (CommRingCat.of R))) P Q)
    {X : Scheme.{u}} (j : X ⟶ G.torsionCarrier n) :
    ∃ C : Scheme.OpenCover.{0,u} X, ∃ idx : C.I₀ → Fin (n * n),
      ∃ r : ∀ i : C.I₀, C.X i ⟶ Spec (CommRingCat.of R),
      ∀ i, C.f i ≫ j ≫ G.torsionIncl n =
        r i ≫ G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 (Spec (CommRingCat.of R))) P Q (idx i) := by
  obtain ⟨e, heover, helabel⟩ := h.exists_splitTorsion G
  let e' : (∐ fun _ : Fin (n * n) => Spec (CommRingCat.of R)) ≅ G.torsionCarrier n :=
    e ≪≫ asIso (pullback.fst (G.torsion n).hom (𝟙 (Spec (CommRingCat.of R))))
  have he' (i : Fin (n*n)) :
      Sigma.ι (fun _ : Fin (n*n) => Spec (CommRingCat.of R)) i ≫
        e'.hom ≫ G.torsionIncl n =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 (Spec (CommRingCat.of R))) P Q i := by
    simpa only [e', Iso.trans_hom, asIso_hom, Category.assoc] using! helabel i
  let D : Scheme.OpenCover.{0,u} (G.torsionCarrier n) :=
    (sigmaOpenCover (fun _ : Fin (n*n) => Spec (CommRingCat.of R))).pushforwardIso e'.hom
  let C : Scheme.OpenCover.{0,u} X := D.pullback₁ j
  refine ⟨C, (fun i => i), (fun i => pullback.snd j (D.f i)), ?_⟩
  intro i
  change pullback.fst j (D.f i) ≫ j ≫ G.torsionIncl n =
    pullback.snd j (D.f i) ≫ G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 (Spec (CommRingCat.of R))) P Q i
  rw [pullback.condition_assoc]
  change pullback.snd j (D.f i) ≫
    (Sigma.ι (fun _ : Fin (n*n) => Spec (CommRingCat.of R)) i ≫ e'.hom) ≫
      G.torsionIncl n = _
  rw [Category.assoc, he'] <;> rfl

#print axioms IsDrinfeldBasisOver.exists_torsionPreimage_label_cover
end VasiuICM.CommGroupSchemeOver
