import RequestProject.Crystalline.IntrinsicDrinfeldBasisSplit

/-! # The product-algebra presentation supplied by an actual basis

This identifies the actual intrinsic kernel over an affine test base with the
spectrum of the product of `n²` copies of that base algebra. Each evaluation
section remains the specified linear combination of the actual basis.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry

/-- The finite-index version permits the base ring to live in any universe. -/
theorem isIso_sigmaSpec_fin (r : ℕ) (A : Type u) [CommRing A] :
    IsIso (sigmaSpec (fun _ : Fin r => CommRingCat.of A)) := by
  let c : Fan (fun _ : Fin r => CommRingCat.of A) :=
    Fan.mk (CommRingCat.of (Fin r → A))
      (fun i => CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin r => A) i))
  let hc : IsLimit c :=
    { lift s := CommRingCat.ofHom (RingHom.pi fun i => (s.π.app ⟨i⟩).hom)
      fac s i := by rfl
      uniq s q h := CommRingCat.hom_ext (DFunLike.ext _ _ fun x => funext fun i =>
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (h ⟨i⟩)) x) }
  have heq : sigmaSpec (fun _ : Fin r => CommRingCat.of A) =
      (colimit.isoColimitCocone ⟨_,
        (IsColimit.precomposeHomEquiv Discrete.natIsoFunctor.symm _).symm
          (isColimitOfPreserves Scheme.Spec (Fan.IsLimit.op hc))⟩).hom := by
    ext1
    simp [c]
  rw [heq]
  infer_instance

end AlgebraicGeometry

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]

theorem IsDrinfeldBasisOver.exists_splitTorsion_spec
    {n : ℕ} [Etale (G.torsion n).hom]
    {A : Type u} [CommRing A] [Algebra R A]
    {P Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R A))) G.hom}
    (h : G.IsDrinfeldBasisOver n (Spec.map (CommRingCat.ofHom (algebraMap R A))) P Q) :
    ∃ e : Spec (CommRingCat.of (Fin (n * n) → A)) ≅
        pullback (G.torsion n).hom (Spec.map (CommRingCat.ofHom (algebraMap R A))),
      (e.hom ≫ pullback.snd (G.torsion n).hom
          (Spec.map (CommRingCat.ofHom (algebraMap R A))) =
        Spec.map (CommRingCat.ofHom (algebraMap A (Fin (n * n) → A)))) ∧
      ∀ i, Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin (n * n) => A) i)) ≫
        e.hom ≫ pullback.fst (G.torsion n).hom
          (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≫ G.torsionIncl n =
        G.toAnthropicRelativeGroupLaw.basisTupleOver n
          (Spec.map (CommRingCat.ofHom (algebraMap R A))) P Q i := by
  obtain ⟨e₀, he₀, hsections⟩ := h.exists_splitTorsion G
  let σ := sigmaSpec (fun _ : Fin (n * n) => CommRingCat.of A)
  letI : IsIso σ := isIso_sigmaSpec_fin (n * n) A
  let e := (asIso σ).symm ≪≫ e₀
  have hσe : σ ≫ e.hom = e₀.hom := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
      IsIso.hom_inv_id_assoc]
  refine ⟨e, ?_, ?_⟩
  · apply (cancel_epi σ).mp
    rw [← Category.assoc, hσe, he₀]
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc]
    change 𝟙 (Spec (CommRingCat.of A)) =
      Sigma.ι (fun _ : Fin (n * n) => Spec (CommRingCat.of A)) i ≫
        sigmaSpec (fun _ : Fin (n * n) => CommRingCat.of A) ≫ _
    rw [ι_sigmaSpec_assoc, ← Spec.map_comp]
    symm
    exact Spec.map_id _
  · intro i
    rw [← ι_sigmaSpec (fun _ : Fin (n * n) => CommRingCat.of A) i,
      Category.assoc, ← Category.assoc σ, hσe]
    exact hsections i

end VasiuICM.CommGroupSchemeOver
