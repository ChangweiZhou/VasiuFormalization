import RequestProject.Reuse.NormalMorphismComposition

noncomputable section
namespace VasiuICM
universe uA uB u1 u2 u3 v1 v2 v3
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
  (σ : A →+* A)
  (P1 : Type u1) (P2 : Type u2) (P3 : Type u3)
  [AddCommGroup P1] [Module A P1] [AddCommGroup P2] [Module A P2]
  [AddCommGroup P3] [Module A P3]
  (M1 : Type v1) (M2 : Type v2) (M3 : Type v3)
  [AddCommGroup M1] [Module B M1] [AddCommGroup M2] [Module B M2]
  [AddCommGroup M3] [Module B M3]
  (Q1 : Submodule A P1) (Q2 : Submodule A P2) (Q3 : Submodule A P3)
  (QM1 : Submodule B M1) (QM2 : Submodule B M2) (QM3 : Submodule B M3)
  (D1 : Q1 →ₛₗ[σ] P1) (D2 : Q2 →ₛₗ[σ] P2) (D3 : Q3 →ₛₗ[σ] P3)
  (F1 : P1 →ₛₗ[σ] P1) (F2 : P2 →ₛₗ[σ] P2) (F3 : P3 →ₛₗ[σ] P3)
  (R1 : P1 → M1) (R2 : P2 → M2) (R3 : P3 → M3)
  (RQ1 : Q1 → QM1) (RQ2 : Q2 → QM2) (RQ3 : Q3 → QM3)

/-- Fixed-choice identity: uniqueness is supplied by the actual lift theorem, not assumed
functoriality. The same original reduction maps occur on both sides. -/
theorem normalOriginalMorphismPair_identity
    (fg : ((P1 →ₗ[A] P1) × (Q1 →ₗ[A] Q1)))
    (hfg : (∀ q : Q1, (fg.2 q : P1) = fg.1 (q : P1)) ∧
      fg.1.comp D1 = D1.comp fg.2 ∧
      fg.1.comp F1 = F1.comp fg.1 ∧
      (∀ v : P1, R1 (fg.1 v) = (LinearMap.id : M1 →ₗ[B] M1) (R1 v)) ∧
      (∀ q : Q1, RQ1 (fg.2 q) = (LinearMap.id : QM1 →ₗ[B] QM1) (RQ1 q)))
    (hu : ∃! z : ((P1 →ₗ[A] P1) × (Q1 →ₗ[A] Q1)),
      (∀ q : Q1, (z.2 q : P1) = z.1 (q : P1)) ∧
      z.1.comp D1 = D1.comp z.2 ∧
      z.1.comp F1 = F1.comp z.1 ∧
      (∀ v : P1, R1 (z.1 v) = (LinearMap.id : M1 →ₗ[B] M1) (R1 v)) ∧
      (∀ q : Q1, RQ1 (z.2 q) = (LinearMap.id : QM1 →ₗ[B] QM1) (RQ1 q))) :
    fg = (LinearMap.id, LinearMap.id) := by
  obtain ⟨z, hz, unique⟩ := hu
  let ident : ((P1 →ₗ[A] P1) × (Q1 →ₗ[A] Q1)) := (LinearMap.id, LinearMap.id)
  have hid : (∀ q : Q1, (ident.2 q : P1) = ident.1 (q : P1)) ∧
      ident.1.comp D1 = D1.comp ident.2 ∧
      ident.1.comp F1 = F1.comp ident.1 ∧
      (∀ v : P1, R1 (ident.1 v) = (LinearMap.id : M1 →ₗ[B] M1) (R1 v)) ∧
      (∀ q : Q1, RQ1 (ident.2 q) = (LinearMap.id : QM1 →ₗ[B] QM1) (RQ1 q)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q; rfl
    · apply LinearMap.ext; intro q; rfl
    · apply LinearMap.ext; intro v; rfl
    · intro v; rfl
    · intro q; rfl
  exact (unique fg hfg).trans (unique ident hid).symm

/-- Composition on three fixed choices. In particular, R2 and RQ2 denote the literal
same middle lift. All five pair properties are retained. -/
theorem normalOriginalMorphismPair_composition
    (g12 : M1 →ₗ[B] M2) (g23 : M2 →ₗ[B] M3)
    (gq12 : QM1 →ₗ[B] QM2) (gq23 : QM2 →ₗ[B] QM3)
    (fg12 : ((P1 →ₗ[A] P2) × (Q1 →ₗ[A] Q2))) (fg23 : ((P2 →ₗ[A] P3) × (Q2 →ₗ[A] Q3))) (fg13 : ((P1 →ₗ[A] P3) × (Q1 →ₗ[A] Q3)))
    (h12 : (∀ q : Q1, (fg12.2 q : P2) = fg12.1 (q : P1)) ∧
      fg12.1.comp D1 = D2.comp fg12.2 ∧
      fg12.1.comp F1 = F2.comp fg12.1 ∧
      (∀ v : P1, R2 (fg12.1 v) = (g12) (R1 v)) ∧
      (∀ q : Q1, RQ2 (fg12.2 q) = (gq12) (RQ1 q)))
    (h23 : (∀ q : Q2, (fg23.2 q : P3) = fg23.1 (q : P2)) ∧
      fg23.1.comp D2 = D3.comp fg23.2 ∧
      fg23.1.comp F2 = F3.comp fg23.1 ∧
      (∀ v : P2, R3 (fg23.1 v) = (g23) (R2 v)) ∧
      (∀ q : Q2, RQ3 (fg23.2 q) = (gq23) (RQ2 q)))
    (h13 : (∀ q : Q1, (fg13.2 q : P3) = fg13.1 (q : P1)) ∧
      fg13.1.comp D1 = D3.comp fg13.2 ∧
      fg13.1.comp F1 = F3.comp fg13.1 ∧
      (∀ v : P1, R3 (fg13.1 v) = (g23.comp g12) (R1 v)) ∧
      (∀ q : Q1, RQ3 (fg13.2 q) = (gq23.comp gq12) (RQ1 q)))
    (hu : ∃! z : ((P1 →ₗ[A] P3) × (Q1 →ₗ[A] Q3)),
      (∀ q : Q1, (z.2 q : P3) = z.1 (q : P1)) ∧
      z.1.comp D1 = D3.comp z.2 ∧
      z.1.comp F1 = F3.comp z.1 ∧
      (∀ v : P1, R3 (z.1 v) = (g23.comp g12) (R1 v)) ∧
      (∀ q : Q1, RQ3 (z.2 q) = (gq23.comp gq12) (RQ1 q))) :
    fg13 = (fg23.1.comp fg12.1, fg23.2.comp fg12.2) := by
  obtain ⟨z, hz, unique⟩ := hu
  rcases h12 with ⟨hc12, hd12, hf12, hr12, hq12⟩
  rcases h23 with ⟨hc23, hd23, hf23, hr23, hq23⟩
  let comp : ((P1 →ₗ[A] P3) × (Q1 →ₗ[A] Q3)) := (fg23.1.comp fg12.1, fg23.2.comp fg12.2)
  have hcomp : (∀ q : Q1, (comp.2 q : P3) = comp.1 (q : P1)) ∧
      comp.1.comp D1 = D3.comp comp.2 ∧
      comp.1.comp F1 = F3.comp comp.1 ∧
      (∀ v : P1, R3 (comp.1 v) = (g23.comp g12) (R1 v)) ∧
      (∀ q : Q1, RQ3 (comp.2 q) = (gq23.comp gq12) (RQ1 q)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact normalMorphism_comp_coe A P1 P2 P3 Q1 Q2 Q3
        fg12.1 fg23.1 fg12.2 fg23.2 hc12 hc23
    · exact normalMorphism_comp_divided A σ P1 P2 P3 Q1 Q2 Q3
        D1 D2 D3 fg12.1 fg23.1 fg12.2 fg23.2 hd12 hd23
    · exact normalMorphism_comp_frobenius A σ P1 P2 P3
        F1 F2 F3 fg12.1 fg23.1 hf12 hf23
    · intro v
      exact (hr23 (fg12.1 v)).trans (congrArg g23 (hr12 v))
    · intro q
      exact (hq23 (fg12.2 q)).trans (congrArg gq23 (hq12 q))
  exact (unique fg13 h13).trans (unique comp hcomp).symm

end VasiuICM
