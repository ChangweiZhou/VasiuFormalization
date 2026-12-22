import RequestProject.Crystalline.AbelianSchemeCore
import RequestProject.Crystalline.VectorGroupModule

/-!
# Open negative witnesses for the abelian-scheme carrier

P3B-0 requires witnesses that each individual abelian-scheme axiom is
restrictive.  The current `CommGroupSchemeOver` carrier contains the
constructed additive group `𝔾ₐ = 𝔸¹_S`.  Over a nonempty base this gives the
first witness: its structure map is smooth, but cannot be proper because it is
affine and non-integral.  The second, finite disconnected witness remains a
precise open proposition rather than a conclusion-equivalent field.
-/

universe u

noncomputable section

namespace VasiuICM.OpenAbelianCarrier

open CategoryTheory Limits AlgebraicGeometry

def smoothNonProperGroupSchemeWitness (S : Scheme.{u}) : Prop :=
  ∃ G : CommGroupSchemeOver S, Smooth G.hom ∧ ¬ IsProper G.hom

def properDisconnectedFibreWitness (S : Scheme.{u}) : Prop :=
  ∃ G : CommGroupSchemeOver S,
    IsProper G.hom ∧ ¬ HasGeometricallyConnectedFibres G.hom

/-- The additive group scheme `𝔾ₐ = 𝔸¹_S`, using the repository's actual
affine-space group law. -/
def additiveGroupScheme (S : Scheme.{u}) : CommGroupSchemeOver S :=
  (VectorGroup.GaVectorGroup S).toCommGroupSchemeOver

/-! ### The finite disconnected carrier target

The next negative witness is the constant order-two group.  Its group law is
still being assembled at the `GrpObj (Over S)` level, but the underlying
finite/proper carrier is already an actual scheme morphism.  Keeping this
carrier named makes the remaining group-law proof a local construction rather
than another search through the extensive coproduct API.
-/

def constantBoolCarrier (S : Scheme.{u}) : Scheme.{u} := S ⨿ S

def constantBoolCarrier_hom (S : Scheme.{u}) : constantBoolCarrier S ⟶ S :=
  Limits.coprod.desc (𝟙 S) (𝟙 S)

instance constantBoolCarrier_isFinite (S : Scheme.{u}) :
  IsFinite (constantBoolCarrier_hom S) := by
  change IsFinite (Limits.coprod.desc (𝟙 S) (𝟙 S))
  infer_instance

instance constantBoolCarrier_isProper (S : Scheme.{u}) :
    IsProper (constantBoolCarrier_hom S) := by
  infer_instance

theorem constantBoolCarrier_not_connected_of_nonempty
    (S : Scheme.{u}) [Nonempty S] :
    ¬ ConnectedSpace (constantBoolCarrier S : Type u) := by
  intro hconnected
  have hsource : _root_.IsConnected
      (Set.univ : Set (constantBoolCarrier S : Type u)) :=
    isConnected_univ
  have hsum : _root_.IsConnected
      (Set.univ : Set ((S : Type u) ⊕ (S : Type u))) := by
    have hpreimage :=
      (AlgebraicGeometry.coprodMk S S).isConnected_preimage
        (s := Set.univ) |>.mpr hsource
    simpa only [Set.preimage_univ] using! hpreimage
  rcases (Sum.isConnected_iff.mp hsum) with ⟨t, ht, hleft⟩ | ⟨t, ht, hright⟩
  · let x : S := Classical.choice (inferInstance : Nonempty S)
    have hx : Sum.inr x ∈ Sum.inl '' t := by
      rw [← hleft]
      exact Set.mem_univ _
    rcases hx with ⟨y, hy⟩
    exact Sum.inl_ne_inr hy.2
  · let x : S := Classical.choice (inferInstance : Nonempty S)
    have hx : Sum.inl x ∈ Sum.inr '' t := by
      rw [← hright]
      exact Set.mem_univ _
    rcases hx with ⟨y, hy⟩
    exact Sum.inr_ne_inl hy.2

@[simp] lemma constantBoolCarrier_hom_inl (S : Scheme.{u}) :
    Limits.coprod.inl ≫ constantBoolCarrier_hom S = 𝟙 S := by
  simp [constantBoolCarrier_hom]

@[simp] lemma constantBoolCarrier_hom_inr (S : Scheme.{u}) :
    Limits.coprod.inr ≫ constantBoolCarrier_hom S = 𝟙 S := by
  simp [constantBoolCarrier_hom]

@[simp] lemma additiveGroupScheme_carrier (S : Scheme.{u}) :
    (additiveGroupScheme S).carrier = 𝔸(VectorGroup.lineIdx.{u}; S) := rfl

@[simp] lemma additiveGroupScheme_hom (S : Scheme.{u}) :
    (additiveGroupScheme S).hom = (𝔸(VectorGroup.lineIdx.{u}; S) ↘ S) := rfl

/-- **The smooth/nonproper negative witness is constructed.**

The nonempty-base hypothesis is necessary: a scheme over the empty scheme is
itself empty, so no group scheme over an empty base can witness nonproperness.
For a nonempty base, `𝔾ₐ → S` is smooth.  If it were proper, its already-affine
structure map would be finite and therefore integral, contradicting Mathlib's
non-integrality theorem for positive-rank affine space. -/
theorem additiveGroupScheme_smooth (S : Scheme.{u}) :
    Smooth (additiveGroupScheme S).hom := by
  change Smooth (𝔸(VectorGroup.lineIdx; S) ↘ S)
  change Smooth (pullback.fst (terminal.from S)
    (terminal.from (Spec <| .of <| MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))))
  apply MorphismProperty.pullback_fst
  rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom MvPolynomial.C))]
  haveI : Smooth (Spec.map (CommRingCat.ofHom MvPolynomial.C)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    change RingHom.Smooth
      (MvPolynomial.C : ULift.{u} ℤ →+* MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))
    rw [RingHom.smooth_def]
    constructor
    · rw [← MvPolynomial.algebraMap_eq, RingHom.formallySmooth_algebraMap]
      infer_instance
    · rw [← MvPolynomial.algebraMap_eq, RingHom.finitePresentation_algebraMap]
      infer_instance
  haveI : IsIso (terminal.from (Spec <| .of <| ULift.{u} ℤ)) :=
    isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal (terminal.from _)
  haveI : Smooth (terminal.from (Spec <| .of <| ULift.{u} ℤ)) := inferInstance
  infer_instance

/-- **The smooth/nonproper witness over every nonempty base scheme.**

The smoothness proof is the actual pullback calculation above.  Nonproperness
uses the actual affine-space integrality theorem: properness plus affineness
would imply finiteness and hence integrality, which is impossible for
positive-rank affine space over a nonempty base. -/
theorem smoothNonProperGroupSchemeWitness_of_nonempty (S : Scheme.{u}) [Nonempty S] :
    smoothNonProperGroupSchemeWitness S := by
  refine ⟨additiveGroupScheme S, additiveGroupScheme_smooth S, ?_⟩
  intro hproper
  haveI : IsProper (𝔸(VectorGroup.lineIdx; S) ↘ S) := by simpa using! hproper
  haveI : IsFinite (𝔸(VectorGroup.lineIdx; S) ↘ S) :=
    (IsFinite.iff_isProper_and_isAffineHom).mpr ⟨inferInstance, inferInstance⟩
  exact (AffineSpace.not_isIntegralHom (S := S) (n := VectorGroup.lineIdx.{u}))
    (inferInstance : IsIntegralHom (𝔸(VectorGroup.lineIdx; S) ↘ S))

theorem smoothNonProperGroupSchemeWitness_spec (R : CommRingCat.{u}) [Nontrivial R] :
    smoothNonProperGroupSchemeWitness (Spec R) :=
  smoothNonProperGroupSchemeWitness_of_nonempty (Spec R)

end VasiuICM.OpenAbelianCarrier
