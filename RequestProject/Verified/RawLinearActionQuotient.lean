import RequestProject.Conditional.LieQuotientTangentModel

/-!
# A raw linear action modulo parabolic variation

This file proves the pure linear-algebra identity underlying Lemma `lem:tangent`
of `Vasiu_integral_models_streamlined.tex`: after quotienting the target of a
raw infinitesimal action by the image of the parabolic, the kernel on the
ambient quotient is the image of the raw stabilizer.
-/

universe uK uH uE

namespace VasiuICM

variable {k : Type uK} {H : Type uH} {E : Type uE}
variable [Field k] [AddCommGroup H] [Module k H]
variable [AddCommGroup E] [Module k E]

/-- **Parabolic variation in the raw tensor action of Lemma `lem:tangent`.**
It is the image of the parabolic submodule under the raw infinitesimal action. -/
def parabolicVariation (ρ : H →ₗ[k] E) (q : Submodule k H) : Submodule k E :=
  q.map ρ

/-- The raw infinitesimal action sends the parabolic into its parabolic
variation, which is the lifting condition for the quotient map in Lemma
`lem:tangent`. -/
theorem le_comap_parabolicVariation (ρ : H →ₗ[k] E) (q : Submodule k H) :
    q ≤ (parabolicVariation ρ q).comap ρ := by
  unfold parabolicVariation
  intro x hx
  apply Submodule.mem_map_of_mem
  exact hx

/-- **Raw action on the ambient quotient in Lemma `lem:tangent`.**  The map
sends the class of `x` modulo `q` to the class of `ρ x` modulo `ρ(q)`; it does
not require `ρ` to annihilate `q`. -/
noncomputable def rawActionOnAmbientQuotient (ρ : H →ₗ[k] E)
    (q : Submodule k H) : H ⧸ q →ₗ[k] E ⧸ parabolicVariation ρ q :=
  q.mapQ (parabolicVariation ρ q) ρ (le_comap_parabolicVariation ρ q)

/-- Application of the quotient raw action to a representative, as used in
Lemma `lem:tangent`. -/
@[simp] theorem rawActionOnAmbientQuotient_mk (ρ : H →ₗ[k] E)
    (q : Submodule k H) (x : H) :
    rawActionOnAmbientQuotient ρ q (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ρ x) := by
  rfl

/-- **Preimage identity for the raw stabilizer in Lemma `lem:tangent`.**
A raw variation lies in `ρ(q)` exactly when its source lies in `ker ρ + q`. -/
theorem mem_parabolicVariation_iff (ρ : H →ₗ[k] E)
    (q : Submodule k H) (x : H) :
    ρ x ∈ parabolicVariation ρ q ↔ x ∈ LinearMap.ker ρ ⊔ q := by
  unfold parabolicVariation
  constructor
  · intro hx
    rw [Submodule.mem_map] at hx
    obtain ⟨y, hyq, hρy⟩ := hx
    have hxy : x - y ∈ LinearMap.ker ρ := by simp [hρy]
    rw [show x = (x - y) + y by exact (sub_add_cancel x y).symm]
    exact Submodule.add_mem_sup hxy hyq
  · intro hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    have : ρ x = ρ b := by rw [← hab]; simp [LinearMap.mem_ker.mp ha]
    rw [this]
    exact Submodule.mem_map_of_mem hb

/-- **Elementwise quotient-kernel identity for Lemma `lem:tangent`.** -/
theorem mem_ker_rawActionOnAmbientQuotient_iff (ρ : H →ₗ[k] E)
    (q : Submodule k H) (x : H) :
    Submodule.Quotient.mk x ∈
        LinearMap.ker (rawActionOnAmbientQuotient ρ q) ↔
      x ∈ LinearMap.ker ρ ⊔ q := by
  simp only [LinearMap.mem_ker, rawActionOnAmbientQuotient_mk]
  rw [Submodule.Quotient.mk_eq_zero, mem_parabolicVariation_iff]

/-- **Raw-action quotient theorem for Lemma `lem:tangent`.**
The kernel after quotienting source by `q` and target by `ρ(q)` is precisely
the image of the raw stabilizer `ker ρ` in the ambient quotient. -/
theorem rawActionOnAmbientQuotient_ker (ρ : H →ₗ[k] E)
    (q : Submodule k H) :
    LinearMap.ker (rawActionOnAmbientQuotient ρ q) =
      LinearMap.range (lieToAmbientQuotient (LinearMap.ker ρ) q) := by
  ext y
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  constructor
  · intro hx
    have hx' : Submodule.Quotient.mk x ∈ LinearMap.ker (rawActionOnAmbientQuotient ρ q) := hx
    rw [mem_ker_rawActionOnAmbientQuotient_iff] at hx'
    rw [Submodule.mem_sup] at hx'
    obtain ⟨a, ha, b, hb, hab⟩ := hx'
    use ⟨a, ha⟩
    simp [lieToAmbientQuotient]
    rw [← hab]
    show Submodule.Quotient.mk a = Submodule.Quotient.mk (a + b)
    rw [Submodule.Quotient.mk_add]
    simp [hb]
  · intro hx
    rw [LinearMap.mem_range] at hx
    obtain ⟨⟨a, ha⟩, hax⟩ := hx
    rw [lieToAmbientQuotient] at hax
    simp at hax
    have hax' : Submodule.Quotient.mk x ∈ LinearMap.ker (rawActionOnAmbientQuotient ρ q) := by
      rw [mem_ker_rawActionOnAmbientQuotient_iff]
      -- a - x ∈ q since mk a = mk x
      have hab : a - x ∈ q := by
        rw [← Submodule.Quotient.mk_eq_zero]
        rw [Submodule.Quotient.mk_sub, hax]
        rw [show ⟦x⟧ = Submodule.Quotient.mk x from rfl]
        exact sub_self _
      -- x = a - (a - x)
      rw [Submodule.mem_sup]
      use a, ha
      use x - a
      constructor
      · have : -(a - x) = x - a := by rw [neg_sub]
        rw [← this]
        exact Submodule.neg_mem _ hab
      · simp
    change Submodule.Quotient.mk x ∈
      LinearMap.ker (rawActionOnAmbientQuotient ρ q)
    exact hax'

/-- The unquotiented composite defining the raw quotient action is the target
quotient class of the original raw action, a commuting formula used by the
compatibility interface for Lemma `lem:tangent`. -/
theorem rawActionOnAmbientQuotient_comp_mkQ (ρ : H →ₗ[k] E)
    (q : Submodule k H) :
    (rawActionOnAmbientQuotient ρ q).comp (Submodule.mkQ q) =
      (Submodule.mkQ (parabolicVariation ρ q)).comp ρ := by
  ext x
  simp

/-- The kernel of the unquotiented equation obtained by composing the raw
action with the target quotient is `ker ρ + q`, as required by the legacy
single-equation compatibility layer for Lemma `lem:tangent`. -/
theorem ker_mkQ_parabolicVariation_comp (ρ : H →ₗ[k] E)
    (q : Submodule k H) :
    LinearMap.ker ((Submodule.mkQ (parabolicVariation ρ q)).comp ρ) =
      LinearMap.ker ρ ⊔ q := by
  ext x
  rw [LinearMap.mem_ker]
  change Submodule.Quotient.mk (ρ x) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact mem_parabolicVariation_iff ρ q x

end VasiuICM
