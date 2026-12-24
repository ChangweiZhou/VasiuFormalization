import RequestProject.Conditional.CompletedAdjacentAlternative
-- Lean v4.37: `grind +suggestions` needs a premise-suggestion engine to be imported.
import Lean.LibrarySuggestions.Default

/-!
# Functorial maps between section-selected henselian factors

This file supplies the general selected-factor map used by the actual completed
stage tower in the streamlined reconstruction of Vasiu's local argument.
-/

namespace VasiuICM.Conditional

variable {R C D V : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing C] [Algebra R C] [CommRing D] [Algebra R D]
  [CommRing V] [Algebra R V] [IsLocalRing V]
  (PC : HenselianFiniteAlgebraDecomposition R C)
  (PD : HenselianFiniteAlgebraDecomposition R D)

/-- **Finite-product projection used in the selected-factor construction in `Vasiu_integral_models_streamlined.tex`.**  Every projection in a henselian finite-product decomposition is surjective. -/
theorem HenselianFiniteAlgebraDecomposition.factorProjection_surjective
    (i : PC.Index) :
    letI := PC.factor_commRing i
    letI := PC.factor_algebra i
    Function.Surjective (PC.factorProjection i) := by
  letI := fun j => PC.factor_commRing j
  letI := fun j => PC.factor_algebra j
  letI := PC.indexDecEq
  intro y
  let x : ∀ j, PC.Factor j := fun j => if h : j = i then h ▸ y else 0
  refine ⟨PC.decomposition.symm x, ?_⟩
  change (PC.decomposition (PC.decomposition.symm x)) i = y
  rw [PC.decomposition.apply_symm_apply]
  simp [x]

/-- **Factor-index identification used in the selected-factor construction of `Vasiu_integral_models_streamlined.tex`.** A map from a decomposed algebra to a local algebra factors through the
section-selected source factor whenever its composite with a map to `V` is the
selected section.
-/
theorem factorization_index_eq_selected
    {W : Type*} [CommRing W] [Algebra R W] [IsLocalRing W]
    (secC : C →ₐ[R] V) (h : C →ₐ[R] W) (t : W →ₐ[R] V)
    (hcomp : t.comp h = secC) (k : PC.Index)
    (g : letI := PC.factor_commRing k; letI := PC.factor_algebra k;
      PC.Factor k →ₐ[R] W)
    (hg : letI := PC.factor_commRing k; letI := PC.factor_algebra k;
      h = g.comp (PC.factorProjection k)) :
    k = selectedFactorIndex (P := PC) secC := by
  -- Lean 4.31: `convert` no longer closes the `choose` identification; apply it directly.
  letI := PC.factor_commRing k
  letI := PC.factor_algebra k
  refine (existsUnique_algFactor_of_map_to_local (P := PC) secC).choose_spec.2 k
    ⟨t.comp g, ?_⟩
  rw [← hcomp, hg]
  rfl

/-- **Selected-factor map from compatible sections (`Vasiu_integral_models_streamlined.tex`,
completed selected tower).**  An algebra map `C → D` compatible with maps to a
local target `V` induces a unique map from the factor selected in `C` to the
factor selected in `D`.  Its composite with the source factor projection is the
original map followed by the target factor projection.
-/
theorem selectedFactorMap_of_compatible_sections
    (f : C →ₐ[R] D) (secC : C →ₐ[R] V) (secD : D →ₐ[R] V)
    (hsec : secD.comp f = secC) :
    let i := selectedFactorIndex (P := PC) secC
    let j := selectedFactorIndex (P := PD) secD
    letI := PC.factor_commRing i
    letI := PC.factor_algebra i
    letI := PD.factor_commRing j
    letI := PD.factor_algebra j
    ∃! g : PC.Factor i →ₐ[R] PD.Factor j,
      g.comp (PC.factorProjection i) =
        (PD.factorProjection j).comp f := by
  convert existsUnique_algFactor_of_map_to_local ( P := PC ) ( secD.comp f ) using 1;
  constructor <;> intro h;
  · convert existsUnique_algFactor_of_map_to_local ( P := PC ) ( secD.comp f ) using 1;
  · convert h.exists.choose_spec using 1;
    constructor <;> intro h;
    · grind +qlia;
    · convert existsUnique_algFactor_of_map_to_local ( P := PC ) ( ( PD.factorProjection ( selectedFactorIndex ( P := PD ) secD ) ).comp f ) using 1;
      · constructor;
        · convert existsUnique_algFactor_of_map_to_local ( P := PC ) ( ( PD.factorProjection ( selectedFactorIndex ( P := PD ) secD ) ).comp f ) using 1;
          · constructor <;> intro h;
            · convert existsUnique_algFactor_of_map_to_local ( P := PC ) ( ( PD.factorProjection ( selectedFactorIndex ( P := PD ) secD ) ).comp f ) using 1;
              exact PD.factor_local _;
            · exact fun _ => h;
          · exact PD.factor_local _;
        · intro h_unique
          obtain ⟨j, hj⟩ := h_unique.exists
          have hj_eq : j = selectedFactorIndex (P := PC) secC := by
            convert factorization_index_eq_selected PC secC ( ( PD.factorProjection ( selectedFactorIndex secD ) ).comp f ) ( selectedCompletedFactorSection secD ) _ j hj.choose hj.choose_spec;
            · exact PD.factor_local _;
            · convert selectedCompletedFactorSection_comp secD using 1;
              swap;
              exact PD;
              constructor <;> intro h <;> simp_all +decide [ funext_iff, AlgHom.ext_iff ];
              convert selectedCompletedFactorSection_comp secD using 1;
              exact ⟨ fun h => AlgHom.ext h, fun h => fun x => congr_arg ( fun f => f x ) h ⟩
          subst hj_eq
          exact (by
          obtain ⟨ g, hg ⟩ := hj;
          refine' ⟨ g, _, _ ⟩ <;> simp_all +decide [ funext_iff, AlgHom.ext_iff ];
          intro y hy x
          obtain ⟨x', hx'⟩ : ∃ x' : C, PC.factorProjection (selectedFactorIndex secC) x' = x := by
            exact PC.factorProjection_surjective ( selectedFactorIndex secC ) x;
          rw [ ← hx', hy ]);
      · exact PD.factor_local _

/-- **Compatibility with selected sections (`Vasiu_integral_models_streamlined.tex`).**  The induced
selected-factor map commutes with the actual maps to the local target `V`.
-/
theorem selectedFactorMap_section_compatible
    (f : C →ₐ[R] D) (secC : C →ₐ[R] V) (secD : D →ₐ[R] V)
    (hsec : secD.comp f = secC) :
    let i := selectedFactorIndex (P := PC) secC
    let j := selectedFactorIndex (P := PD) secD
    letI := PC.factor_commRing i
    letI := PC.factor_algebra i
    letI := PD.factor_commRing j
    letI := PD.factor_algebra j
    let g := (selectedFactorMap_of_compatible_sections PC PD f secC secD hsec).choose
    (selectedCompletedFactorSection (P := PD) secD).comp g =
      selectedCompletedFactorSection (P := PC) secC := by
  have := selectedFactorMap_of_compatible_sections PC PD f secC secD hsec;
  convert this.choose_spec.1;
  constructor;
  · exact fun h => this.choose_spec.1;
  · intro h
    have hDsec := selectedCompletedFactorSection_comp (P := PD) secD
    have hCsec := selectedCompletedFactorSection_comp (P := PC) secC
    simp_all +decide [ funext_iff, AlgHom.ext_iff ];
    intro x
    obtain ⟨y, hy⟩ : ∃ y : C, PC.factorProjection (selectedFactorIndex secC) y = x := by
      exact PC.factorProjection_surjective _ x;
    -- Lean 4.31: `grind +suggestions` no longer finds this; close it by hand.
    subst hy
    rw [h y, ← hDsec (f y), ← hCsec y]
    exact DFunLike.congr_fun hsec y

/-- **Identity compatibility (`Vasiu_integral_models_streamlined.tex`).**  The selected-factor
map induced by an identity map and the same section is the identity.
-/
theorem selectedFactorMap_id
    (secC : C →ₐ[R] V) :
    let i := selectedFactorIndex (P := PC) secC
    letI := PC.factor_commRing i
    letI := PC.factor_algebra i
    (selectedFactorMap_of_compatible_sections PC PC (AlgHom.id R C) secC secC
      (by ext; rfl)).choose = AlgHom.id R (PC.Factor i) := by
  have := Exists.choose_spec ( selectedFactorMap_of_compatible_sections PC PC ( AlgHom.id R C ) secC secC rfl );
  exact Eq.symm ( this.2 _ ( by simp +decide ) )

/-- **Composition compatibility (`Vasiu_integral_models_streamlined.tex`).**  Induced maps between
section-selected factors compose in the same way as the original compatible
algebra maps.
-/
theorem selectedFactorMap_comp
    {E : Type*} [CommRing E] [Algebra R E]
    (PE : HenselianFiniteAlgebraDecomposition R E)
    (f : C →ₐ[R] D) (g : D →ₐ[R] E)
    (secC : C →ₐ[R] V) (secD : D →ₐ[R] V) (secE : E →ₐ[R] V)
    (hf : secD.comp f = secC) (hg : secE.comp g = secD) :
    let i := selectedFactorIndex (P := PC) secC
    let j := selectedFactorIndex (P := PD) secD
    let k := selectedFactorIndex (P := PE) secE
    letI := PC.factor_commRing i
    letI := PC.factor_algebra i
    letI := PD.factor_commRing j
    letI := PD.factor_algebra j
    letI := PE.factor_commRing k
    letI := PE.factor_algebra k
    let F := (selectedFactorMap_of_compatible_sections PC PD f secC secD hf).choose
    let G := (selectedFactorMap_of_compatible_sections PD PE g secD secE hg).choose
    let GF := (selectedFactorMap_of_compatible_sections PC PE (g.comp f) secC secE
      (by
        ext x
        exact (congrArg (fun h => h (f x)) hg).trans (congrArg (fun h => h x) hf))).choose
    G.comp F = GF := by
  apply Exists.choose_spec (selectedFactorMap_of_compatible_sections PC PE (g.comp f) secC secE (by
  simp +decide [ ← hf, ← hg, AlgHom.comp_assoc ])) |>.2;
  convert congr_arg ( fun x => x.comp f ) ( Exists.choose_spec ( selectedFactorMap_of_compatible_sections PD PE g secD secE hg ) |>.1 ) using 1; all_goals grind +suggestions

end VasiuICM.Conditional
namespace VasiuICM.Conditional

variable {R C V W : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing C] [Algebra R C] [CommRing V] [Algebra R V] [IsLocalRing V]
  [CommRing W] [Algebra R W] [IsLocalRing W]

/-
**Selected-factor map to an arbitrary compatible local target.**  If
`C → W → V` is the selected section and `W` is local, the map `C → W` factors
uniquely through the section-selected factor of any henselian decomposition of
`C`.  This is the one-sided form of factor-selection functoriality used to
compare independently selected adjacent factors.
-/
theorem selectedFactorMap_to_local
    (P : HenselianFiniteAlgebraDecomposition R C)
    (secC : C →ₐ[R] V) (h : C →ₐ[R] W) (t : W →ₐ[R] V)
    (hcomp : t.comp h = secC) :
    let j := selectedFactorIndex (P := P) secC
    letI := P.factor_commRing j
    letI := P.factor_algebra j
    ∃! g : P.Factor j →ₐ[R] W,
      g.comp (P.factorProjection j) = h := by
  obtain ⟨k, hk⟩ := VasiuICM.Conditional.existsUnique_algFactor_of_map_to_local (P := P) h;
  obtain ⟨g, hg⟩ := hk.left
  have hk_eq_selected : k = selectedFactorIndex secC := by
    convert VasiuICM.Conditional.factorization_index_eq_selected P secC h t hcomp k g _;
    exact hg
  subst hk_eq_selected
  use g
  simp [hg];
  grind +suggestions

end VasiuICM.Conditional