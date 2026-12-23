import RequestProject.Crystalline.AffineEffectiveDescent

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search on
-- `S ⊗[R] Polynomial S` runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# From additive Čech `1`-cocycles to actual `G_a`-torsors, over an affine base

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I §2: an additive Čech `1`-cocycle for a cover
  glues the trivial `G_a`-torsors on the pieces of the cover into a torsor, and
  cohomologous cocycles glue to isomorphic torsors.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I.

## Scope of this module (round M-CRYS 6S, §§9–10, affine pilot)

The base is affine, `X = Spec R`, and the fppf cover is a single affine map
`c : Spec S ⟶ Spec R` with `S` flat over `R` (§13 of the round brief allows the
first implementation of the reconstruction step to be the affine pilot; the
cocycle/coboundary/torsor *definitions* themselves are base independent and live
in `RequestProject/Crystalline/CechH1VectorGroup.lean` and
`RequestProject/Crystalline/AdditiveGaTorsor.lean`).

In this affine model the double overlap `Spec S ×_{Spec R} Spec S` is
`Spec (S ⊗[R] S)` and a morphism `Spec (S ⊗[R] S) ⟶ 𝔸¹` is an element of
`S ⊗[R] S`, so:

* an **additive Čech `1`-cocycle** is an element `a : S ⊗[R] S` with
  `a₁₃ = a₁₂ + a₂₃` (`VasiuICM.CechGa.Affine.IsCocycle`), the orientation being
  the one fixed in `CechH1VectorGroup.lean`;
* the **coboundary** of a `0`-cochain `b : S` is `δb = 1 ⊗ b − b ⊗ 1`;
* `Z¹`, `B¹` and `Ȟ¹` are actual additive groups.

The trivial `G_a`-torsor over the cover is `𝔸¹_S = Spec S[t]`, and the cocycle
`a` is turned into the actual descent datum

`γ : S[t] → S ⊗[R] S[t]`, `t ↦ 1 ⊗ t + a`,

whose effectivity is **not** re-proved here: it is imported from round 6Q
(`RequestProject/Crystalline/AffineEffectiveDescent.lean`, itself resting on
`RequestProject/Verified/FlatModuleDescent.lean`).  The descended object is an
actual scheme `T ⟶ Spec R`, and 6Q's base-change isomorphism is exactly the
trivialization of `T` over the cover.

Nothing in this module relates torsors to extensions of group schemes.

## Main declarations

* `VasiuICM.CechGa.Affine.IsCocycle`, `VasiuICM.CechGa.Affine.cobound`,
  `VasiuICM.CechGa.Affine.isCocycle_cobound`.
* `VasiuICM.CechGa.Affine.Z1`, `VasiuICM.CechGa.Affine.B1`,
  `VasiuICM.CechGa.Affine.CechH1`, `VasiuICM.CechGa.Affine.cechClass`,
  `VasiuICM.CechGa.Affine.cechClass_eq_iff`.
* `VasiuICM.CechGa.Affine.gammaOf`, `VasiuICM.CechGa.Affine.descentDatum` — the
  actual fppf descent datum attached to a cocycle.
* `VasiuICM.CechGa.Affine.torsorAlg`, `VasiuICM.CechGa.Affine.torsorScheme`,
  `VasiuICM.CechGa.Affine.torsorProj` — the actual descended affine scheme over
  `Spec R`, obtained from round 6Q.
* `VasiuICM.CechGa.Affine.trivializationIso` — the actual isomorphism
  `Spec S ×_{Spec R} T ≅ 𝔸¹_S` over `Spec S`: the reconstructed torsor is
  trivialized by the cover.
* `VasiuICM.CechGa.Affine.isDescentHom_taylor`,
  `VasiuICM.CechGa.Affine.torsorAlgEquivOfCobound`,
  `VasiuICM.CechGa.Affine.torsorSchemeIsoOfCobound`,
  `VasiuICM.CechGa.Affine.torsorSchemeIsoOfCobound_hom_proj` — cohomologous
  cocycles reconstruct isomorphic torsors, by an actual isomorphism of schemes
  over `Spec R`.
* `VasiuICM.CechGa.Affine.transition_of_reconstructed` — reading the transition
  cocycle back off the reconstructed torsor returns the cocycle one started
  from.
-/

universe u

open TensorProduct CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace VasiuICM
namespace CechGa
namespace Affine

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-! ## 1. Additive Čech `1`-cocycles in the affine model -/

/-- The face map `a ↦ a₁₂`, `x ⊗ y ↦ x ⊗ (y ⊗ 1)`, of the affine Čech complex:
the pullback of a function on the double overlap along the projection
`(u₁, u₂, u₃) ↦ (u₁, u₂)`. -/
def face₁₂ : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id R S) Algebra.TensorProduct.includeLeft

/-- The face map `a ↦ a₂₃`, `x ⊗ y ↦ 1 ⊗ (x ⊗ y)`. -/
def face₂₃ : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.includeRight

/-- The face map `a ↦ a₁₃`, `x ⊗ y ↦ x ⊗ (1 ⊗ y)`. -/
def face₁₃ : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id R S) Algebra.TensorProduct.includeRight

variable {R S}

@[simp] lemma face₁₂_tmul (x y : S) : face₁₂ R S (x ⊗ₜ y) = x ⊗ₜ (y ⊗ₜ (1 : S)) := by
  simp [face₁₂]

@[simp] lemma face₂₃_tmul (x y : S) : face₂₃ R S (x ⊗ₜ y) = (1 : S) ⊗ₜ (x ⊗ₜ y) := by
  simp [face₂₃]

@[simp] lemma face₁₃_tmul (x y : S) : face₁₃ R S (x ⊗ₜ y) = x ⊗ₜ ((1 : S) ⊗ₜ y) := by
  simp [face₁₃]

/-- **The additive Čech cocycle condition** `a₁₃ = a₁₂ + a₂₃` on the triple
overlap, with the orientation convention of
`RequestProject/Crystalline/CechH1VectorGroup.lean`. -/
def IsCocycle (a : S ⊗[R] S) : Prop :=
  face₁₃ R S a = face₁₂ R S a + face₂₃ R S a

/-- **The coboundary of a `0`-cochain** `b : S`, i.e. `δb = p₂^*b − p₁^*b`. -/
def cobound (b : S) : S ⊗[R] S := (1 : S) ⊗ₜ b - b ⊗ₜ (1 : S)

@[simp] lemma cobound_zero : cobound (R := R) (0 : S) = 0 := by simp [cobound]

lemma cobound_add (b b' : S) :
    cobound (R := R) (b + b') = cobound (R := R) b + cobound (R := R) b' := by
  simp only [cobound, TensorProduct.tmul_add, TensorProduct.add_tmul]
  abel

/-- **A coboundary is a cocycle.** -/
theorem isCocycle_cobound (b : S) : IsCocycle (cobound (R := R) b) := by
  simp only [IsCocycle, cobound, map_sub, face₁₂_tmul, face₂₃_tmul, face₁₃_tmul]
  abel

theorem IsCocycle.add {a a' : S ⊗[R] S} (h : IsCocycle a) (h' : IsCocycle a') :
    IsCocycle (a + a') := by
  simp only [IsCocycle, map_add] at *
  rw [h, h']
  abel

theorem IsCocycle.neg {a : S ⊗[R] S} (h : IsCocycle a) : IsCocycle (-a) := by
  simp only [IsCocycle, map_neg] at *
  rw [h]
  abel

theorem isCocycle_zero : IsCocycle (0 : S ⊗[R] S) := by simp [IsCocycle]

variable (R S)

/-- **The group `Z¹` of additive Čech `1`-cocycles** for the affine cover
`Spec S ⟶ Spec R`, an actual additive subgroup of `S ⊗[R] S`. -/
def Z1 : AddSubgroup (S ⊗[R] S) where
  carrier := {a | IsCocycle a}
  add_mem' h h' := h.add h'
  zero_mem' := isCocycle_zero
  neg_mem' h := h.neg

variable {R S}

@[simp] lemma mem_Z1 {a : S ⊗[R] S} : a ∈ Z1 R S ↔ IsCocycle a := Iff.rfl

variable (R S)

/-- **The coboundary homomorphism** `δ : C⁰ → Z¹`, `b ↦ 1 ⊗ b − b ⊗ 1`. -/
def delta : S →+ Z1 R S where
  toFun b := ⟨cobound b, isCocycle_cobound b⟩
  map_zero' := by ext; simp
  map_add' b b' := by ext; simpa using! cobound_add (R := R) b b'

/-- **The group `B¹` of coboundaries**, an actual subgroup of `Z¹`. -/
def B1 : AddSubgroup (Z1 R S) := (delta R S).range

/-- **The fixed-cover Čech cohomology group** `Ȟ¹(c, O) = Z¹/B¹` of the affine
cover `Spec S ⟶ Spec R`. -/
abbrev CechH1 : Type u := Z1 R S ⧸ B1 R S

/-- The Čech class of a cocycle. -/
def cechClass (z : Z1 R S) : CechH1 R S := QuotientAddGroup.mk' (B1 R S) z

variable {R S}

@[simp] lemma cechClass_add (z w : Z1 R S) :
    cechClass R S (z + w) = cechClass R S z + cechClass R S w := map_add _ _ _

/-- Two cocycles have the same Čech class exactly when they differ by an actual
coboundary. -/
theorem cechClass_eq_iff (z w : Z1 R S) :
    cechClass R S z = cechClass R S w ↔ ∃ b : S, cobound (R := R) b = (w : S ⊗[R] S) - z := by
  rw [cechClass, cechClass, QuotientAddGroup.mk'_eq_mk', ]
  constructor
  · rintro ⟨c, ⟨b, rfl⟩, hb⟩
    exact ⟨b, by rw [← hb]; simp [delta]⟩
  · rintro ⟨b, hb⟩
    refine ⟨delta R S b, ⟨b, rfl⟩, ?_⟩
    ext
    simp only [delta, AddSubgroup.coe_add, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hb]
    abel

/-! ## 2. The descent datum attached to a cocycle -/

variable (R S)

/-- The inclusion `S ⊗[R] S → S ⊗[R] S[t]` of "functions on the double overlap"
into "functions on the double overlap, constant in `t`". -/
def iota : S ⊗[R] S →ₐ[R] S ⊗[R] Polynomial S :=
  Algebra.TensorProduct.map (AlgHom.id R S) (IsScalarTower.toAlgHom R S (Polynomial S))

variable {R S}

@[simp] lemma iota_tmul (x y : S) :
    iota R S (x ⊗ₜ y) = x ⊗ₜ (Polynomial.C y) := by
  simp [iota, IsScalarTower.toAlgHom_apply]

/-- **The coaction attached to a cocycle** `a`: the `S`-algebra homomorphism
`γ : S[t] → S ⊗[R] S[t]` with `γ t = 1 ⊗ t + a`.  Geometrically this is the
descent datum on the trivial torsor `𝔸¹_S` whose transition on the double
overlap is the translation by `a`. -/
def gammaOf (a : S ⊗[R] S) : Polynomial S →ₐ[S] S ⊗[R] Polynomial S :=
  Polynomial.aeval ((1 : S) ⊗ₜ Polynomial.X + iota R S a)

@[simp] lemma gammaOf_X (a : S ⊗[R] S) :
    gammaOf a Polynomial.X = (1 : S) ⊗ₜ Polynomial.X + iota R S a := by
  simp [gammaOf]

/-- The multiplication map `S ⊗[R] S → S`, i.e. restriction of a function on the
double overlap to the diagonal. -/
def mult : S ⊗[R] S →ₐ[R] S := Algebra.TensorProduct.lmul' R

@[simp] lemma mult_tmul (x y : S) : mult (R := R) (x ⊗ₜ y) = x * y := by simp [mult]

/-- The total multiplication map on the triple overlap, `x ⊗ (y ⊗ z) ↦ x y z`. -/
def multTriple : S ⊗[R] (S ⊗[R] S) →ₐ[R] S :=
  Algebra.TensorProduct.lift (AlgHom.id R S) (mult (R := R)) (fun _ _ => Commute.all _ _)

@[simp] lemma multTriple_tmul (x y z : S) :
    multTriple (R := R) (x ⊗ₜ (y ⊗ₜ z)) = x * (y * z) := by
  simp [multTriple]

lemma multTriple_face₁₂ (a : S ⊗[R] S) : multTriple (face₁₂ R S a) = mult (R := R) a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]

lemma multTriple_face₂₃ (a : S ⊗[R] S) : multTriple (face₂₃ R S a) = mult (R := R) a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]

lemma multTriple_face₁₃ (a : S ⊗[R] S) : multTriple (face₁₃ R S a) = mult (R := R) a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]

/-- **A cocycle vanishes on the diagonal.** -/
theorem mult_eq_zero_of_isCocycle {a : S ⊗[R] S} (h : IsCocycle a) : mult (R := R) a = 0 := by
  have := congrArg (multTriple (R := R)) h
  rw [map_add, multTriple_face₁₂, multTriple_face₂₃, multTriple_face₁₃] at this
  have h2 : mult (R := R) a + mult (R := R) a = mult (R := R) a + 0 := by
    rw [add_zero]; exact this.symm
  exact add_left_cancel h2

/-! ### The counit and coassociativity laws -/

/-- The counit `S ⊗[R] S[t] → S[t]` as an actual `S`-algebra homomorphism. -/
def epsAlg : S ⊗[R] Polynomial S →ₐ[S] Polynomial S :=
  Algebra.TensorProduct.lift (Algebra.ofId S (Polynomial S)) (AlgHom.id R (Polynomial S))
    (fun _ _ => Commute.all _ _)

@[simp] lemma epsAlg_tmul (s : S) (p : Polynomial S) :
    epsAlg (R := R) (s ⊗ₜ p) = Polynomial.C s * p := by
  simp [epsAlg, Algebra.ofId_apply]

lemma counit_eq_epsAlg (z : S ⊗[R] Polynomial S) :
    FlatDescent.counit (R := R) z = epsAlg (R := R) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s p => simp [Algebra.smul_def]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

lemma epsAlg_iota (a : S ⊗[R] S) :
    epsAlg (R := R) (iota R S a) = Polynomial.C (mult (R := R) a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, Polynomial.C_add]

/-- The map `z ↦ (id ⊗ γ) z` on `S ⊗[R] S[t]`, as an actual `S`-algebra
homomorphism. -/
def Phi (a : S ⊗[R] S) :
    S ⊗[R] Polynomial S →ₐ[S] S ⊗[R] (S ⊗[R] Polynomial S) :=
  Algebra.TensorProduct.map (AlgHom.id S S) ((gammaOf a).restrictScalars R)

/-- The map `z ↦ (id ⊗ η) z` on `S ⊗[R] S[t]`, as an actual `S`-algebra
homomorphism. -/
def Psi : S ⊗[R] Polynomial S →ₐ[S] S ⊗[R] (S ⊗[R] Polynomial S) :=
  Algebra.TensorProduct.map (AlgHom.id S S)
    (Algebra.TensorProduct.includeRight : Polynomial S →ₐ[R] S ⊗[R] Polynomial S)

@[simp] lemma Phi_tmul (a : S ⊗[R] S) (s : S) (p : Polynomial S) :
    Phi a (s ⊗ₜ p) = s ⊗ₜ gammaOf a p := by simp [Phi]

@[simp] lemma Psi_tmul (s : S) (p : Polynomial S) :
    Psi (R := R) (s ⊗ₜ p) = s ⊗ₜ ((1 : S) ⊗ₜ p) := by simp [Psi]

lemma lTensor_gamma_eq_Phi (a : S ⊗[R] S) (z : S ⊗[R] Polynomial S) :
    LinearMap.lTensor S (((gammaOf a).toLinearMap).restrictScalars R) z = Phi a z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s p => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]

lemma lTensor_eta_eq_Psi (z : S ⊗[R] Polynomial S) :
    LinearMap.lTensor S (FlatDescent.eta (R := R) (S := S) (N := Polynomial S)) z
      = Psi (R := R) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s p => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]

/-- The inclusion of "functions on the triple overlap" into "functions on the
triple overlap, constant in `t`". -/
def iotaTriple : S ⊗[R] (S ⊗[R] S) →ₐ[R] S ⊗[R] (S ⊗[R] Polynomial S) :=
  Algebra.TensorProduct.map (AlgHom.id R S) (iota R S)

@[simp] lemma iotaTriple_tmul (x : S) (w : S ⊗[R] S) :
    iotaTriple (x ⊗ₜ w) = x ⊗ₜ iota R S w := by simp [iotaTriple]

lemma gammaOf_C (a : S ⊗[R] S) (y : S) :
    gammaOf a (Polynomial.C y) = y ⊗ₜ (1 : Polynomial S) := by
  have : (Polynomial.C y : Polynomial S) = algebraMap S (Polynomial S) y := rfl
  rw [this, AlgHom.commutes]
  rfl

lemma iotaTriple_face₁₂ (a w : S ⊗[R] S) :
    iotaTriple (face₁₂ R S w) = Phi a (iota R S w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [gammaOf_C]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

lemma iotaTriple_face₂₃ (a : S ⊗[R] S) :
    iotaTriple (face₂₃ R S a) = (1 : S) ⊗ₜ iota R S a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, TensorProduct.tmul_add]

lemma iotaTriple_face₁₃ (w : S ⊗[R] S) :
    iotaTriple (face₁₃ R S w) = Psi (R := R) (iota R S w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

/-- **The descent datum on the trivial torsor determined by a cocycle**: an
actual `AlgebraDescentDatum` in the sense of round 6Q. -/
def descentDatum {a : S ⊗[R] S} (h : IsCocycle a) :
    FlatDescent.AlgebraDescentDatum R S (Polynomial S) where
  gamma := gammaOf a
  counit_gamma c := by
    have hX : (epsAlg (R := R)).comp (gammaOf a) = AlgHom.id S (Polynomial S) := by
      refine Polynomial.algHom_ext ?_
      simp [gammaOf_X, epsAlg_iota, mult_eq_zero_of_isCocycle h]
    rw [counit_eq_epsAlg]
    exact congrArg (fun f => f c) hX
  coassoc c := by
    have hX : (Phi a).comp (gammaOf a) = (Psi (R := R)).comp (gammaOf a) := by
      refine Polynomial.algHom_ext ?_
      have hK := congrArg (iotaTriple (R := R)) h
      rw [map_add, iotaTriple_face₁₂ a, iotaTriple_face₂₃, iotaTriple_face₁₃] at hK
      simp only [AlgHom.coe_comp, Function.comp_apply, gammaOf_X, map_add, Phi_tmul,
        Psi_tmul, gammaOf_X]
      rw [hK, TensorProduct.tmul_add]
      abel
    rw [lTensor_gamma_eq_Phi, lTensor_eta_eq_Psi]
    exact congrArg (fun f => f c) hX

/-! ## 3. The reconstructed torsor as an actual scheme (round 6Q descent) -/

/-- **The algebra of the reconstructed torsor**: the equalizer
`{f : S[t] | γ f = 1 ⊗ f}`, an actual `R`-subalgebra of `S[t]`. -/
def torsorAlg {a : S ⊗[R] S} (h : IsCocycle a) : Subalgebra R (Polynomial S) :=
  (descentDatum h).descAlg

/-- **The reconstructed torsor as an actual scheme** over `Spec R`, produced by
the round 6Q effectivity theorem; no new effectivity statement is proved. -/
def torsorScheme {a : S ⊗[R] S} (h : IsCocycle a) : Scheme.{u} :=
  (descentDatum h).descendedScheme

/-- The actual structure morphism `T ⟶ Spec R` of the reconstructed torsor. -/
def torsorProj {a : S ⊗[R] S} (h : IsCocycle a) :
    torsorScheme h ⟶ Spec (CommRingCat.of R) :=
  (descentDatum h).descendedHom

variable [Module.Flat R S]

/-- **The reconstructed torsor is trivialized by the cover**: its base change
along `Spec S ⟶ Spec R` is the trivial torsor `𝔸¹_S = Spec S[t]`.  This is
exactly round 6Q's base-change isomorphism. -/
def trivializationIso {a : S ⊗[R] S} (h : IsCocycle a) :
    pullback (FlatDescent.coverHom R S) (torsorProj h)
      ≅ Spec (CommRingCat.of (Polynomial S)) :=
  (descentDatum h).baseChangeIso

/-- The trivialization is an isomorphism **over the cover** `Spec S`. -/
lemma trivializationIso_inv_fst {a : S ⊗[R] S} (h : IsCocycle a) :
    (trivializationIso h).inv ≫ pullback.fst (FlatDescent.coverHom R S) (torsorProj h)
      = Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))) :=
  (descentDatum h).baseChangeIso_inv_fst

end Affine
end CechGa
end VasiuICM

namespace VasiuICM
namespace CechGa
namespace Affine

/-! ## 4. Cohomologous cocycles reconstruct isomorphic torsors

This is the fixed-cover half of the comparison of §10 of the round brief: two
cocycles differing by the coboundary `δb` produce the *same* torsor up to an
actual isomorphism over the base, the isomorphism being induced by the
translation `t ↦ t + b` of the trivial torsor. -/

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

theorem IsCocycle.sub_cobound {a : S ⊗[R] S} (h : IsCocycle a) (b : S) :
    IsCocycle (a - cobound (R := R) b) := by
  simpa [sub_eq_add_neg] using! h.add (isCocycle_cobound (R := R) b).neg

lemma cobound_neg (b : S) : cobound (R := R) (-b) = -cobound (R := R) b := by
  simp [cobound, TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  abel

/-- A general form of the identification of `lTensor` with the tensor product of
algebra homomorphisms, used to turn the descent laws into identities of algebra
homomorphisms. -/
lemma lTensor_eq_map (f : Polynomial S →ₐ[S] Polynomial S) (z : S ⊗[R] Polynomial S) :
    LinearMap.lTensor S ((f.toLinearMap).restrictScalars R) z
      = Algebra.TensorProduct.map (AlgHom.id S S) (f.restrictScalars R) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s p => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]

@[simp] lemma taylorAlgHom_C (b y : S) :
    Polynomial.taylorAlgHom b (Polynomial.C y) = Polynomial.C y := by
  simp

@[simp] lemma taylorAlgHom_X (b : S) :
    Polynomial.taylorAlgHom b (Polynomial.X : Polynomial S) = Polynomial.X + Polynomial.C b := by
  simp

lemma taylorAlgHom_cancel (r s : S) (hrs : r + s = 0) (p : Polynomial S) :
    Polynomial.taylorAlgHom r (Polynomial.taylorAlgHom s p) = p := by
  simp [Polynomial.taylor_taylor, hrs]

lemma map_taylor_iota (b : S) (w : S ⊗[R] S) :
    Algebra.TensorProduct.map (AlgHom.id S S)
        ((Polynomial.taylorAlgHom b).restrictScalars R) (iota R S w) = iota R S w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]

/-- **The translation `t ↦ t + b` is a morphism of descent data** from the datum
of `a − δb` to the datum of `a`. -/
theorem isDescentHom_taylor {a a' : S ⊗[R] S} (h : IsCocycle a) (h' : IsCocycle a')
    (b : S) (hb : a' = a - cobound (R := R) b) :
    FlatDescent.IsDescentHom (descentDatum h') (descentDatum h)
      (Polynomial.taylorAlgHom b) := by
  have key : (gammaOf a).comp (Polynomial.taylorAlgHom b)
      = (Algebra.TensorProduct.map (AlgHom.id S S)
          ((Polynomial.taylorAlgHom b).restrictScalars R)).comp (gammaOf a') := by
    refine Polynomial.algHom_ext ?_
    have hCb : gammaOf a (Polynomial.C b) = b ⊗ₜ (1 : Polynomial S) := gammaOf_C a b
    have hiota : iota R S a' = iota R S a - iota R S (cobound (R := R) b) := by
      rw [hb, map_sub]
    have hcb : iota R S (cobound (R := R) b)
        = (1 : S) ⊗ₜ (Polynomial.C b) - b ⊗ₜ (1 : Polynomial S) := by
      simp [cobound, map_sub]
    simp only [AlgHom.coe_comp, Function.comp_apply, gammaOf_X, map_add, taylorAlgHom_X,
      hCb, map_taylor_iota, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      AlgHom.restrictScalars_apply, taylorAlgHom_X, taylorAlgHom_C, map_one,
      TensorProduct.tmul_add, hiota, hcb, map_sub]
    abel
  intro c
  rw [lTensor_eq_map]
  exact congrArg (fun f => f c) key

/-- **The induced isomorphism of the descended algebras**: cohomologous cocycles
have isomorphic torsor algebras, by an actual isomorphism of `R`-algebras. -/
def torsorAlgEquivOfCobound {a a' : S ⊗[R] S} (h : IsCocycle a) (h' : IsCocycle a')
    (b : S) (hb : a' = a - cobound (R := R) b) :
    torsorAlg h' ≃ₐ[R] torsorAlg h := by
  have hb' : a = a' - cobound (R := R) (-b) := by
    rw [cobound_neg, hb]; abel
  refine AlgEquiv.ofAlgHom
    (FlatDescent.descAlgHom _ _ (isDescentHom_taylor h h' b hb))
    (FlatDescent.descAlgHom _ _ (isDescentHom_taylor h' h (-b) hb')) ?_ ?_
  · exact AlgHom.ext fun f => Subtype.ext (taylorAlgHom_cancel b (-b) (by ring) _)
  · exact AlgHom.ext fun f => Subtype.ext (taylorAlgHom_cancel (-b) b (by ring) _)

/-- **Cohomologous cocycles reconstruct isomorphic torsors**, as actual schemes
over `Spec R`. -/
def torsorSchemeIsoOfCobound {a a' : S ⊗[R] S} (h : IsCocycle a) (h' : IsCocycle a')
    (b : S) (hb : a' = a - cobound (R := R) b) :
    torsorScheme h' ≅ torsorScheme h :=
  Scheme.Spec.mapIso
    ((torsorAlgEquivOfCobound h h' b hb).toRingEquiv.toCommRingCatIso).symm.op

/-- The isomorphism of the previous declaration is an isomorphism **over the
base** `Spec R`. -/
lemma torsorSchemeIsoOfCobound_hom_proj {a a' : S ⊗[R] S} (h : IsCocycle a)
    (h' : IsCocycle a') (b : S) (hb : a' = a - cobound (R := R) b) :
    (torsorSchemeIsoOfCobound h h' b hb).hom ≫ torsorProj h = torsorProj h' := by
  simp only [torsorSchemeIsoOfCobound, torsorProj, FlatDescent.AlgebraDescentDatum.descendedHom,
    Functor.mapIso_hom, Scheme.Spec_map, ← Spec.map_comp]
  -- Mathlib v4.34: `simp only` no longer unfolds the `mapIso` here.
  try (show Spec.map _ ≫ _ = _; rw [← Spec.map_comp])
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  exact (torsorAlgEquivOfCobound h h' b hb).symm.commutes r

/-! ## 5. The transition cocycle of the reconstructed torsor

By construction the descent datum of the reconstructed torsor translates the
coordinate `t` of the trivial torsor by exactly `a` on the double overlap: the
Čech cocycle read off from the reconstructed trivialized torsor is the cocycle
we started from. -/

/-- **Reading the transition cocycle back off the reconstructed torsor returns
the original cocycle**: the descent datum moves the coordinate `t` of the
trivial torsor `𝔸¹_S` by exactly `a`. -/
theorem transition_of_reconstructed (a : S ⊗[R] S) :
    gammaOf a Polynomial.X - (1 : S) ⊗ₜ Polynomial.X = iota R S a := by
  rw [gammaOf_X]
  abel

end Affine
end CechGa
end VasiuICM

end
