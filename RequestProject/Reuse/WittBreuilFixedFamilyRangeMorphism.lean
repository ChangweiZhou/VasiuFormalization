import RequestProject.Reuse.WittBreuilRangeWindowMorphism
import RequestProject.Reuse.BreuilRangeRestrictionFunctorial

/-! UNCOMPILED coherent family of reverse range windows. Operators are chosen once per object. -/
noncomputable section
namespace VasiuICM
universe uK uJ uQ uI

theorem wittBreuil_exists_fixedFamilyRangeMorphism :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (J : Type uJ) (Q : J → Type uQ) [∀ i, AddCommGroup (Q i)] [∀ i, Module S (Q i)]
      (κ : J → Type uI) (b : ∀ i, Module.Basis (κ i) S (Q i)) [∀ i, Finite (κ i)],
    let P := fun i => ringHomTensorCarrier S S σ (Q i)
    letI : ∀ i, AddCommGroup (P i) := fun i => ringHomTensorAddCommGroup S S σ (Q i)
    letI : ∀ i, Module S (P i) := fun i => ringHomTensorTargetModule S S σ (Q i)
    ∀ (φ : ∀ i, Q i →ₗ[S] P i)
      (ht : ∀ i, Module.IsTorsionBy S (P i ⧸ LinearMap.range (φ i)) E),
    ∃ ψ : ∀ i, P i →ₗ[S] Q i,
    ∃ D : ∀ i, LinearMap.range (φ i) →ₛₗ[σ] P i,
    ∃ F : ∀ i, P i →ₛₗ[σ] P i,
      (∀ i,
        (φ i).comp (ψ i) = E • (LinearMap.id : P i →ₗ[S] P i) ∧
        (ψ i).comp (φ i) = E • (LinearMap.id : Q i →ₗ[S] Q i) ∧
        (∀ q : Q i, D i ((φ i).rangeRestrict q) = ringHomTensorTmul S S σ (Q i) 1 q) ∧
        (∀ z : P i, F i z = ringHomTensorTmul S S σ (Q i) 1 (ψ i z)) ∧
        (∀ z : P i, E • z ∈ LinearMap.range (φ i)) ∧
        (∀ (a : Ideal.span {E}) (v : P i) (q : LinearMap.range (φ i)),
          (q : P i) = (a : S) • v → D i q = wittFinTwoDividedFrobenius p k a • F i v) ∧
        Submodule.span S (Set.range (D i)) = ⊤) ∧
      (∀ (i j : J) (f : Q i →ₗ[S] Q j)
        (hf : ∀ q, ringHomTensorMap S S σ (Q i) (Q j) f (φ i q) = φ j (f q)),
        let fσ := ringHomTensorMap S S σ (Q i) (Q j) f;
        let h := breuilRangeRestriction S σ (Q i) (Q j) (φ i) (φ j) f hf;
        (∀ z, f (ψ i z) = ψ j (fσ z)) ∧
        (∀ q, (h q : P j) = fσ (q : P i)) ∧
        (∀ q, h ((φ i).rangeRestrict q) = (φ j).rangeRestrict (f q)) ∧
        (∀ q, fσ (D i q) = D j (h q)) ∧
        (∀ z, fσ (F i z) = F j (fσ z))) ∧
      (∀ i, ∃ hi : ∀ q,
        ringHomTensorMap S S σ (Q i) (Q i) (LinearMap.id : Q i →ₗ[S] Q i) (φ i q) = φ i q,
        breuilRangeRestriction S σ (Q i) (Q i) (φ i) (φ i) LinearMap.id hi = LinearMap.id) ∧
      (∀ (i j l : J) (f : Q i →ₗ[S] Q j) (g : Q j →ₗ[S] Q l)
        (hf : ∀ q, ringHomTensorMap S S σ (Q i) (Q j) f (φ i q) = φ j (f q))
        (hg : ∀ q, ringHomTensorMap S S σ (Q j) (Q l) g (φ j q) = φ l (g q)),
        ∃ hgf : ∀ q, ringHomTensorMap S S σ (Q i) (Q l) (g.comp f) (φ i q) = φ l ((g.comp f) q),
          breuilRangeRestriction S σ (Q i) (Q l) (φ i) (φ l) (g.comp f) hgf =
            (breuilRangeRestriction S σ (Q j) (Q l) (φ j) (φ l) g hg).comp
              (breuilRangeRestriction S σ (Q i) (Q j) (φ i) (φ j) f hf)) := by
  classical
  intro p _ k _ _ _ S E σ J Q _ _ κ b _ P
  letI : ∀ i, AddCommGroup (P i) := fun i => ringHomTensorAddCommGroup S S σ (Q i)
  letI : ∀ i, Module S (P i) := fun i => ringHomTensorTargetModule S S σ (Q i)
  intro φ ht
  letI : IsDomain S := wittFinTwo_isDomain p k
  have hobj := fun i => breuilCokernel_exists_rangeWindowOperators S (Q i) (κ i) (b i) E
    (wittFinTwoRelation_ne_zero p k) σ (φ i) (ht i)
  choose ψ D F hp hpback hD hF hcontain hact hspan using hobj
  refine ⟨ψ, D, F, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hp i, hpback i, hD i, hF i, hcontain i, hact i, hspan i⟩
  · intro i j f hf
    have hinj := (breuilCokernel_existsUnique_reversePair S (Q j) (κ j) (b j) E
      (wittFinTwoRelation_ne_zero p k) σ (φ j) (fun z => ht j (x := z))).1
    obtain ⟨hψ, h, hcoe, hread, hdiv, hfrob⟩ := breuilRangeWindow_morphismSquares
      S σ E (Q i) (Q j) (φ i) (ψ i) (φ j) (ψ j) (D i) (F i) (D j) (F j) f
      hinj (fun z => LinearMap.congr_fun (hp i) z) (fun z => LinearMap.congr_fun (hp j) z)
      (hD i) (hD j) (hF i) (hF j) hf
    have heq := breuilRangeRestriction_unique S σ (Q i) (Q j) (φ i) (φ j) f hf h hcoe
    subst h
    exact ⟨hψ, hcoe, hread, hdiv, hfrob⟩
  · intro i
    exact breuilRangeRestriction_identity S σ (Q i) (φ i)
  · intro i j l f g hf hg
    exact breuilRangeRestriction_composition S σ (Q i) (Q j) (Q l)
      (φ i) (φ j) (φ l) f g hf hg

end VasiuICM
#print axioms VasiuICM.wittBreuil_exists_fixedFamilyRangeMorphism
