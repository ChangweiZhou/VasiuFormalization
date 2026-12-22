import Mathlib.RingTheory.Kaehler.Basic

/-! Precompose an actual derivation along an actual algebra homomorphism;
extend a proved scalar-generator formula to every original differential.
No differential basis or comparison premise beyond the generator formula. -/
noncomputable section
namespace VasiuICM
variable {K B R M : Type*} [CommRing K] [CommRing B] [CommRing R]
  [Algebra K B] [Algebra K R] [AddCommGroup M]
  [Module R M] [Module K M]

def derivationAlongAlgHom (α : B →ₐ[K] R) (D : Derivation K R M) :
    letI : Module B M := Module.compHom M α.toRingHom
    Derivation K B M := by
  letI : Module B M := Module.compHom M α.toRingHom
  refine
    { toLinearMap := D.toLinearMap.comp α.toLinearMap
      map_one_eq_zero' := ?_
      leibniz' := ?_ }
  · change D (α 1) = 0
    rw [map_one, D.map_one_eq_zero]
  · intro a b
    change D (α (a*b)) = α a • D (α b) + α b • D (α a)
    rw [map_mul, D.leibniz]

@[simp] theorem derivationAlongAlgHom_apply (α : B →ₐ[K] R)
    (D : Derivation K R M) (b : B) :
    letI : Module B M := Module.compHom M α.toRingHom
    derivationAlongAlgHom α D b = D (α b) := rfl

theorem derivationAlongAlgHom_scalarTower [IsScalarTower K R M]
    (α : B →ₐ[K] R) :
    letI : Module B M := Module.compHom M α.toRingHom
    IsScalarTower K B M := by
  letI : Module B M := Module.compHom M α.toRingHom
  constructor
  intro k b m
  change α (k • b) • m = k • (α b • m)
  have h : α (k • b) = k • α b := α.toLinearMap.map_smul k b
  rw [h, smul_assoc]

theorem additive_kaehler_eq_of_smul_D
    [Module B M] [IsScalarTower K B M] (D : Derivation K B M)
    (f : Ω[B⁄K] →+ M)
    (h : ∀ c d : B, f (c • KaehlerDifferential.D K B d) = c • D d)
    (ω : Ω[B⁄K]) :
    f ω = D.liftKaehlerDifferential ω := by
  have hmem : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D K B)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hall : ∀ c : B, f (c • ω) = c • D.liftKaehlerDifferential ω := by
    induction hmem using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨d, rfl⟩ := hx
        intro c
        rw [Derivation.liftKaehlerDifferential_comp_D]
        exact h c d
    | zero =>
        intro c
        simp
    | add x y _ _ hx hy =>
        intro c
        simp only [smul_add, map_add, hx c, hy c]
    | smul a x _ hx =>
        intro c
        rw [smul_smul, hx (c*a), map_smul, smul_smul]
  simpa only [one_smul] using! hall 1

end VasiuICM
#print axioms VasiuICM.derivationAlongAlgHom
#print axioms VasiuICM.additive_kaehler_eq_of_smul_D

