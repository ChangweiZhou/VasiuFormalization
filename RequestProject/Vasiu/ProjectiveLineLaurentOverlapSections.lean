import RequestProject.Vasiu.ProjectiveLineLaurentOverlapRing
import RequestProject.Vasiu.ProjectiveLineTwoChartCover
import RequestProject.Vasiu.AffineH1RingRestrictions

/-! Narrow exact donor slice: ChangweiZhou/arithmetic-cohomology,
commit bacd8e777db85d54809ede1730f61c6b8a5e5809,
Geometry/P1Charts.lean lines 48–49 and 69–135, git blob
5d626e952ef0844e320a23f1314f32276766b371, SHA256
102c612d788c488d26cb2c7a0ab304b1250ab8d3c4bd18e5d99a11f2f4d18404.
Original donor has no copyright header. Proof bodies retained; imports reuse
only the checked restriction-ring helper, not TwoChartGluing. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization ArithCoh.Geom
namespace VasiuICM.ProjectiveLine
variable (R : Type u) [CommRing R]

lemma basicOpen_Xprod : Proj.basicOpen (P1Grading R) (Xprod (R := R)) = U₀ R ⊓ U₁ R :=
  Proj.basicOpen_mul _ _ _

/-! ### Section-level chart isomorphisms -/

variable {R}

/-- `Γ(D₊(f), 𝒪) ≃+* Away f` (Mathlib's `Proj.basicOpenIsoAway`). -/
def secAway (f : MvPolynomial (Fin 2) R) {m : ℕ} (hf : f ∈ P1Grading R m) (hm : 0 < m) :
    Γ(P1Proj R, Proj.basicOpen (P1Grading R) f) ≃+* Away (P1Grading R) f :=
  (Proj.basicOpenIsoAway (P1Grading R) f hf hm).symm.commRingCatIsoToRingEquiv

lemma secAway_symm_apply (f : MvPolynomial (Fin 2) R) {m : ℕ} (hf : f ∈ P1Grading R m)
    (hm : 0 < m) (a : Away (P1Grading R) f) :
    (secAway f hf hm).symm a = (Proj.awayToSection (P1Grading R) f).hom a := rfl

variable (R) in
/-- `Γ(U₀, 𝒪) ≃+* R[x]`. -/
def secEquiv₀ : Γ(P1Proj R, U₀ R) ≃+* Polynomial R :=
  (secAway (Xc 0) (Xc_mem 0) one_pos).trans (chartEquiv (R := R) 0 1 zero_ne_one_fin2)

variable (R) in
/-- `Γ(U₁, 𝒪) ≃+* R[y]`. -/
def secEquiv₁ : Γ(P1Proj R, U₁ R) ≃+* Polynomial R :=
  (secAway (Xc 1) (Xc_mem 1) one_pos).trans (chartEquiv (R := R) 1 0 one_ne_zero_fin2)

variable (R) in
/-- Restriction along the equality `U₀ ⊓ U₁ = D₊(X₀X₁)`, as a ring isomorphism. -/
def overlapResEquiv :
    Γ(P1Proj R, U₀ R ⊓ U₁ R) ≃+* Γ(P1Proj R, Proj.basicOpen (P1Grading R) (Xprod (R := R))) :=
  RingEquiv.ofRingHom (resO (basicOpen_Xprod R).le) (resO (basicOpen_Xprod R).ge)
    (by ext s; simp) (by ext s; simp)

variable (R) in
/-- `Γ(U₀ ⊓ U₁, 𝒪) ≃+* R[x, x⁻¹]`. -/
def secEquiv₀₁ : Γ(P1Proj R, U₀ R ⊓ U₁ R) ≃+* LaurentPolynomial R :=
  (overlapResEquiv R).trans ((secAway (Xprod (R := R)) Xprod_mem (by norm_num)).trans
    overlapEquiv)

lemma awayToSection_res {f g x : MvPolynomial (Fin 2) R} {e : ℕ} (hg : g ∈ P1Grading R e)
    (hx : x = f * g) (a : Away (P1Grading R) f) (h : Proj.basicOpen (P1Grading R) x ≤
      Proj.basicOpen (P1Grading R) f) :
    resO h ((Proj.awayToSection (P1Grading R) f).hom a) =
      (Proj.awayToSection (P1Grading R) x).hom (awayMap (P1Grading R) hg hx a) := by
  have := congrArg (fun φ => φ.hom a) (Proj.awayMap_awayToSection (P1Grading R) hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at this
  rw [this]
  rfl

/-- **Restriction from `U₀` to `U₀ ⊓ U₁` in chart coordinates: `f(x) ↦ f(x)`.** -/
theorem secEquiv₀₁_res₀ (s : Γ(P1Proj R, U₀ R)) :
    secEquiv₀₁ R (resO inf_le_left s) = Polynomial.toLaurent (secEquiv₀ R s) := by
  obtain ⟨a, rfl⟩ := (secAway (Xc 0) (Xc_mem (R := R) 0) one_pos).symm.surjective s
  simp only [secEquiv₀₁, secEquiv₀, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  change overlapEquiv (R := R) ((secAway (R := R) _ _ _) (resO _ (resO _ ((secAway (R := R) _ _ _).symm a)))) = _
  rw [resO_resO, secAway_symm_apply,
    awayToSection_res (Xc_mem 1) rfl a, ← secAway_symm_apply _ Xprod_mem (by norm_num),
    RingEquiv.apply_symm_apply, overlapEquiv_resLeft]

/-- **Restriction from `U₁` to `U₀ ⊓ U₁` in chart coordinates: `g(y) ↦ g(x⁻¹)`.** -/
theorem secEquiv₀₁_res₁ (t : Γ(P1Proj R, U₁ R)) :
    secEquiv₀₁ R (resO inf_le_right t) =
      LaurentPolynomial.invert (Polynomial.toLaurent (secEquiv₁ R t)) := by
  obtain ⟨a, rfl⟩ := (secAway (Xc 1) (Xc_mem (R := R) 1) one_pos).symm.surjective t
  simp only [secEquiv₀₁, secEquiv₁, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  change overlapEquiv (R := R) ((secAway (R := R) _ _ _) (resO _ (resO _ ((secAway (R := R) _ _ _).symm a)))) = _
  rw [resO_resO, secAway_symm_apply,
    awayToSection_res (Xc_mem 0) (mul_comm _ _) a, ← secAway_symm_apply _ Xprod_mem (by norm_num),
    RingEquiv.apply_symm_apply, overlapEquiv_resRight]

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.secEquiv₀₁_res₀
#print axioms VasiuICM.ProjectiveLine.secEquiv₀₁_res₁
