import RequestProject.Crystalline.VectorGroupModule

/-!
# Hostile test: Frobenius is additive but **not** linear (round M-CRYS 6D, §6)

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §1: the classifying functor of vector
  extensions is a functor on the category of `O_S`-modules, whose morphisms are
  the `O_S`-**linear** maps of vector groups.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I §1.

## What this file proves

Round M-CRYS 6C defined the morphisms of vector groups to be arbitrary
homomorphisms of the underlying additive group schemes,

```text
VectorGroupHom n m S := GroupSchemeHomOver (V(O_S^n)) (V(O_S^m)),
```

and called them "linear maps".  This file is the counterexample which shows
that this is a strictly larger category than the Mazur–Messing one.

Over the base `S = Spec F_p[t]` the Frobenius `x ↦ x^p` of `𝔾ₐ = V(O_S)`

* **is** an actual homomorphism of group schemes
  (`VasiuICM.VectorGroup.frobGroupHom`), and
* **is not** a linear morphism of vector groups
  (`VasiuICM.VectorGroup.not_isLinear_frob`),

because the scalar `t` is not fixed by Frobenius:
`F(t·x) = t^p x^p ≠ t x^p = t·F(x)`.  The test is *not* run on `F_p`-valued
points, where the scalar Frobenius would accidentally look linear; it is run on
the `S`-point `x = t` of the affine line over `S = Spec F_p[t]`, giving
`t^{2p} ≠ t^{p+1}`.

Consequently the two types

```text
GroupSchemeHomOver (V(O_S^n)) (V(O_S^m))    and    LinearVectorGroupHomOver …
```

may **not** be identified, and no function may produce the second from the
first while preserving the underlying morphism of carriers
(`VasiuICM.VectorGroup.no_linearisation_of_groupSchemeHom`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AffineSpace
open scoped MonObj

noncomputable section

namespace VasiuICM

namespace VectorGroup

variable {S : Scheme.{u}}

/-! ## 1. The Frobenius endomorphism of the affine line -/

/-- **The `p`-power Frobenius of the affine line** `A¹_S ⟶ A¹_S`, given on the
coordinate by `x ↦ x^p`. -/
def frob (p : ℕ) (S : Scheme.{u}) : 𝔸(lineIdx.{u}; S) ⟶ 𝔸(lineIdx.{u}; S) :=
  homOfVector (proj lineIdx.{u} S) (fun i => (coord S i) ^ p)

@[reassoc (attr := simp)]
lemma frob_proj (p : ℕ) : frob p S ≫ proj lineIdx.{u} S = proj lineIdx.{u} S := by
  simp [frob]

@[simp] lemma frob_appTop_coord (p : ℕ) (i : lineIdx.{u}) :
    (frob p S).appTop (coord S i) = (coord S i) ^ p := by
  simp [frob]

/-- The coordinate of a point composed with Frobenius is the `p`-th power of
its coordinate. -/
lemma appTop_comp_frob {X : Scheme.{u}} (p : ℕ) (h : X ⟶ 𝔸(lineIdx.{u}; S)) (i : lineIdx.{u}) :
    (h ≫ frob p S).appTop (coord S i) = (h.appTop (coord S i)) ^ p := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, frob_appTop_coord, map_pow]

/-! ## 2. In characteristic `p` the Frobenius is an additive homomorphism -/

/-- If `p` vanishes in `R`, then it vanishes in the global sections of every
scheme over `Spec R`. -/
lemma natCast_eq_zero_of_over {R : CommRingCat.{u}} (p : ℕ) (hR : (p : R) = 0)
    {X : Scheme.{u}} (π : X ⟶ Spec R) : (p : Γ(X, ⊤)) = 0 := by
  have h1 : (p : Γ(Spec R, ⊤)) = 0 := by
    rw [← map_natCast (Scheme.ΓSpecIso R).inv.hom p, hR, map_zero]
  rw [← map_natCast π.appTop.hom p, h1, map_zero]

/-- **Frobenius is additive in characteristic `p`.**  On the actual fibre
product `A¹_S ×_S A¹_S` the coordinate identity `(x + y)^p = x^p + y^p` holds
whenever `p` is prime and vanishes in the global sections. -/
lemma add_comp_frob {R : CommRingCat.{u}} {p : ℕ} (hp : p.Prime) (hR : (p : R) = 0) :
    add lineIdx.{u} (Spec R) ≫ frob p (Spec R)
      = pullback.map (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
          (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
          (frob p (Spec R)) (frob p (Spec R)) (𝟙 (Spec R)) (by simp) (by simp)
        ≫ add lineIdx.{u} (Spec R) := by
  refine hom_ext ?_ ?_
  · simp
  · intro i
    have hchar : ((p : Γ(Limits.pullback (proj lineIdx.{u} (Spec R))
        (proj lineIdx.{u} (Spec R)), ⊤))) = 0 :=
      natCast_eq_zero_of_over p hR
        (pullback.fst (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
          ≫ proj lineIdx.{u} (Spec R))
    have h1 : pullback.map (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
          (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
          (frob p (Spec R)) (frob p (Spec R)) (𝟙 (Spec R)) (by simp) (by simp)
        ≫ pullback.fst (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
        = pullback.fst (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
          ≫ frob p (Spec R) := by simp
    have h2 : pullback.map (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
          (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
          (frob p (Spec R)) (frob p (Spec R)) (𝟙 (Spec R)) (by simp) (by simp)
        ≫ pullback.snd (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
        = pullback.snd (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))
          ≫ frob p (Spec R) := by simp
    rw [appTop_comp_frob, appTop_comp_add, h1, h2, appTop_comp_frob, appTop_comp_frob,
      add, homOfVector_appTop_coord]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp
      ((pullback.fst (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))).appTop
        (coord (Spec R) i))
      ((pullback.snd (proj lineIdx.{u} (Spec R)) (proj lineIdx.{u} (Spec R))).appTop
        (coord (Spec R) i))
    rw [hr, hchar]
    ring

/-- **The Frobenius of `𝔾ₐ` is an actual homomorphism of group schemes** over a
base of characteristic `p`.

This is the object round M-CRYS 6C would have called a "linear map of vector
groups"; the next section shows that it is not one. -/
def frobGroupHom {R : CommRingCat.{u}} {p : ℕ} (hp : p.Prime) (hR : (p : R) = 0) :
    GroupSchemeHomOver (affineSpaceGroup lineIdx.{u} (Spec R))
      (affineSpaceGroup lineIdx.{u} (Spec R)) where
  toHom := frob p (Spec R)
  hom_over := frob_proj p
  map_one := by
    show zero lineIdx.{u} (Spec R) ≫ frob p (Spec R) = zero lineIdx.{u} (Spec R)
    refine hom_ext ?_ ?_
    · simp
    · intro i
      rw [appTop_comp_frob]
      simp [zero, hp.pos.ne']
  map_mul := by
    show add lineIdx.{u} (Spec R) ≫ frob p (Spec R) = _
    rw [add_comp_frob hp hR]
    rfl

@[simp] lemma frobGroupHom_toHom {R : CommRingCat.{u}} {p : ℕ} (hp : p.Prime)
    (hR : (p : R) = 0) : (frobGroupHom hp hR).toHom = frob p (Spec R) := rfl

/-! ## 3. The Frobenius is not linear

The test algebra is `F_p[t]`: the base is `S = Spec F_p[t]` and the test point
is the `S`-point `t` of the affine line, so that the scalar `t` is *not* a
Frobenius fixed point.  On `F_p`-valued points the failure would be invisible. -/

/-- The `S`-point of `A¹_S` given by a global section `r` of the base. -/
def constPt (S : Scheme.{u}) (r : Γ(S, ⊤)) : S ⟶ 𝔸(lineIdx.{u}; S) :=
  homOfVector (𝟙 S) (fun _ => r)

@[reassoc (attr := simp)]
lemma constPt_proj (S : Scheme.{u}) (r : Γ(S, ⊤)) :
    constPt S r ≫ proj lineIdx.{u} S = 𝟙 S := by simp [constPt]

@[simp] lemma constPt_appTop_coord (S : Scheme.{u}) (r : Γ(S, ⊤)) (i : lineIdx.{u}) :
    (constPt S r).appTop (coord S i) = r := by simp [constPt]

/-- **The scalar-linearity identity fails for Frobenius.**

If the Frobenius `x ↦ x^p` were linear for the actual scalar action of the
vector group `𝔾ₐ`, then for the `S`-point `r` of the affine line one would have
`(r · r)^p = r · r^p`, i.e. `r^{2p} = r^{p+1}` in `Γ(S, ⊤)`. -/
theorem pow_eq_of_isLinear_frob {p : ℕ} {S : Scheme.{u}} (r : Γ(S, ⊤))
    (L : LinearVectorGroupHomOver (GaVectorGroup S) (GaVectorGroup S))
    (hL : L.toHom = frob p S) : r ^ (2 * p) = r ^ (p + 1) := by
  have hcompat : constPt S r ≫ proj lineIdx.{u} S
      = constPt S r ≫ (GaVectorGroup S).toCommGroupSchemeOver.hom := rfl
  have key := L.ptSmul_comp (constPt S r) (constPt S r) hcompat
  have hsmul : (GaVectorGroup S).action.ptSmul (constPt S r) (constPt S r) hcompat
      = pullback.lift (constPt S r) (constPt S r) hcompat ≫ scalarMul lineIdx.{u} S := rfl
  have hsmul' : ∀ (h' : constPt S r ≫ proj lineIdx.{u} S
        = (constPt S r ≫ L.toHom) ≫ (GaVectorGroup S).toCommGroupSchemeOver.hom),
      (GaVectorGroup S).action.ptSmul (constPt S r) (constPt S r ≫ L.toHom) h'
        = pullback.lift (constPt S r) (constPt S r ≫ L.toHom) h'
          ≫ scalarMul lineIdx.{u} S := fun _ => rfl
  rw [hsmul, hsmul'] at key
  have hfp : constPt S r ≫ proj lineIdx.{u} S
      = (constPt S r ≫ frob p S) ≫ proj lineIdx.{u} S := by
    rw [Category.assoc, frob_proj]
  have keyf : (pullback.lift (constPt S r) (constPt S r) hcompat
        ≫ scalarMul lineIdx.{u} S) ≫ frob p S
      = pullback.lift (constPt S r) (constPt S r ≫ frob p S) hfp
          ≫ scalarMul lineIdx.{u} S := by
    simp only [hL] at key
    exact key
  have h1 := congrArg
    (fun f : S ⟶ 𝔸(lineIdx.{u}; S) => f.appTop (coord S (PUnit.unit : lineIdx.{u}))) keyf
  simp only [appTop_comp_frob, coord_lift_scalarMul, constPt_appTop_coord] at h1
  have h3 : (pullback.lift (constPt S r) (constPt S r) hcompat
      ≫ scalarMul lineIdx.{u} S).appTop (coord S (PUnit.unit : lineIdx.{u})) = r * r := by
    have h4 := coord_lift_scalarMul (constPt S r) (constPt S r) hcompat
      (PUnit.unit : lineIdx.{u})
    simpa using! h4
  rw [h3] at h1
  have h2 : (r * r) ^ p = r ^ (2 * p) := by
    rw [← pow_two, ← pow_mul, mul_comm]
  rw [← h2, h1, pow_succ, mul_comm]

/-- **Hostile test (§6): the Frobenius of `𝔾ₐ` over `S = Spec F_p[t]` is an
additive homomorphism of group schemes which is not a linear morphism of vector
groups.**

The witness is the scalar `t`, which is not a Frobenius fixed point:
`F(t·t) = t^{2p}` while `t·F(t) = t^{p+1}`, and `2p ≠ p+1` for `p` prime.  The
test is deliberately not made on `F_p`-valued points, where the scalar
Frobenius acts trivially. -/
theorem not_isLinear_frob {p : ℕ} (hp : p.Prime) :
    ¬ ∃ L : LinearVectorGroupHomOver
        (GaVectorGroup (Spec (CommRingCat.of (Polynomial (ZMod p)))))
        (GaVectorGroup (Spec (CommRingCat.of (Polynomial (ZMod p))))),
      L.toHom = frob p (Spec (CommRingCat.of (Polynomial (ZMod p)))) := by
  rintro ⟨L, hL⟩
  have hpow := pow_eq_of_isLinear_frob
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ZMod p)))).inv
      (Polynomial.X : Polynomial (ZMod p))) L hL
  have himg : ((Polynomial.X : Polynomial (ZMod p)) ^ (2 * p))
      = ((Polynomial.X : Polynomial (ZMod p)) ^ (p + 1)) := by
    have h1 := congrArg
      (fun s => (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ZMod p)))).hom s) hpow
    simpa [← CommRingCat.comp_apply] using! h1
  haveI : Fact p.Prime := ⟨hp⟩
  have hdeg := congrArg Polynomial.natDegree himg
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg
  have hp1 : p = 1 := by omega
  exact hp.one_lt.ne' hp1

/-- **The two morphism types may not be identified** (round M-CRYS 6D, §6).

There is no function turning every homomorphism of the underlying group schemes
of two vector groups into a linear morphism with the same underlying morphism of
carriers: applying such a function to the Frobenius of `𝔾ₐ` over
`Spec F_p[t]` would contradict `not_isLinear_frob`.

Hence `GroupSchemeHomOver (V(O_S^n)) (V(O_S^m))` is *strictly larger* than the
Mazur–Messing category of linear maps, and the identification made in round
M-CRYS 6C is unjustified. -/
theorem no_linearisation_of_groupSchemeHom {p : ℕ} (hp : p.Prime)
    (F : ∀ (S : Scheme.{0}) (V W : VectorGroupSchemeOver S),
      GroupSchemeHomOver V.toCommGroupSchemeOver W.toCommGroupSchemeOver →
      LinearVectorGroupHomOver V W)
    (hF : ∀ (S : Scheme.{0}) (V W : VectorGroupSchemeOver S)
      (f : GroupSchemeHomOver V.toCommGroupSchemeOver W.toCommGroupSchemeOver),
      (F S V W f).toHom = f.toHom) : False := by
  have hR : ((p : ℕ) : CommRingCat.of (Polynomial (ZMod p))) = 0 := by
    show ((p : ℕ) : Polynomial (ZMod p)) = 0
    simp
  refine not_isLinear_frob hp ⟨F _ _ _ (frobGroupHom hp hR), ?_⟩
  rw [hF]
  rfl

end VectorGroup

end VasiuICM
