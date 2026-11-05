import RequestProject.Reuse.WittCharPFullCompatibleRelativeCokernelMap
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uC uK uL uM uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (C : Type uC) [CommRing C] [CharP C p]
  (m : Type uM) [Field m] [CharP m p] [PerfectRing m p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (ρC : C →+* m) (hC : Function.Surjective ρC)
  (N M L : ℕ) (hN : (RingHom.ker ρA)^N = ⊥)
  (hM : (RingHom.ker ρB)^M = ⊥) (hL : (RingHom.ker ρC)^L = ⊥)
  (q : B →+* C) (v : l →+* m) (hqv : ρC.comp q = v.comp ρB)
  (a : B →+* A) (r : l →+* k) (har : ρA.comp a = r.comp ρB)
  (b : C →+* A) (s : m →+* k) (hbs : ρA.comp b = s.comp ρC)
  (hba : b.comp q = a)

variable (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]

variable
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D) = ⊤)

variable (f' : A →+* C) (t' : k →+* m) (hft' : ρC.comp f' = t'.comp ρA)
  (hff : q.comp f = f') (htt : v.comp t = t')
include hB hC hM hL hqv har hbs hft hba hact hD hff htt in
def wittCharPFullCompatibleRelativeTensorMapNormalized :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft');
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft');
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft'));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') P;
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) ((wittCharPRestrictedSubring p B l ρB hB M hM).subtype.comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := wittCharPFullRelativeScalarTower p A k B ρA hA N hN f (RingHom.ker a);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP;
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) f');
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) ((wittCharPRestrictedSubring p C m ρC hC L hL).subtype.comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft'));
  letI := wittCharPFullRelativeScalarTower p A k C ρA hA N hN f' (RingHom.ker b);
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := f'.toAlgebra;
  ((wittRestrictedIdeal p B (RingHom.ker a)) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)) →ₗ[(WittVector p A)] ((wittRestrictedIdeal p C (RingHom.ker b)) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)) := by
  subst f'
  subst t'
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)))
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) ((wittCharPRestrictedSubring p B l ρB hB M hM).subtype.comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := wittCharPFullRelativeScalarTower p A k B ρA hA N hN f (RingHom.ker a)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (q.comp f))
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) ((wittCharPRestrictedSubring p C m ρC hC L hL).subtype.comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)))
  letI := wittCharPFullRelativeScalarTower p A k C ρA hA N hN (q.comp f) (RingHom.ker b)
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := (q.comp f).toAlgebra
  exact (wittCharPFullCompatibleRelativeTensorMap p A k ρA hA N hN B C q a b hba f P)

include hB hC hM hL hqv har hbs hft hba hact hD hff htt in
def wittCharPFullCompatibleRelativeCokernelMapNormalized :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft');
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft');
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft'));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') P;
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) ((wittCharPRestrictedSubring p B l ρB hB M hM).subtype.comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := wittCharPFullRelativeScalarTower p A k B ρA hA N hN f (RingHom.ker a);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP;
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) f');
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) ((wittCharPRestrictedSubring p C m ρC hC L hL).subtype.comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft'));
  letI := wittCharPFullRelativeScalarTower p A k C ρA hA N hN f' (RingHom.ker b);
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := f'.toAlgebra;
  (wittCharPFullRelativeCokernel p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P Q hIP D F hact hD hproj) →+ (wittCharPFullRelativeCokernel p A k C m ρA hA ρC hC N L hN hL f' t' hft' A k ρA hA N hN b s hbs P Q hIP D F hact hD hproj) := by
  subst f'
  subst t'
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)))
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) ((wittCharPRestrictedSubring p B l ρB hB M hM).subtype.comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := wittCharPFullRelativeScalarTower p A k B ρA hA N hN f (RingHom.ker a)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (q.comp f))
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) ((wittCharPRestrictedSubring p C m ρC hC L hL).subtype.comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)))
  letI := wittCharPFullRelativeScalarTower p A k C ρA hA N hN (q.comp f) (RingHom.ker b)
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := (q.comp f).toAlgebra
  exact wittCharPFullCompatibleRelativeCokernelMap p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P Q hIP D F hact hD hproj

include hB hC hM hL hqv har hbs hft hba hact hD hff htt in
theorem wittCharPFullCompatibleRelativeCokernelMapNormalized_mk :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft');
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft');
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft'));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft') P;
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) ((wittCharPRestrictedSubring p B l ρB hB M hM).subtype.comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := wittCharPFullRelativeScalarTower p A k B ρA hA N hN f (RingHom.ker a);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP;
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) f');
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) ((wittCharPRestrictedSubring p C m ρC hC L hL).subtype.comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL f' t' hft'));
  letI := wittCharPFullRelativeScalarTower p A k C ρA hA N hN f' (RingHom.ker b);
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)));
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) f') (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := f'.toAlgebra;
  ∀ z : ((wittRestrictedIdeal p B (RingHom.ker a)) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)), wittCharPFullCompatibleRelativeCokernelMapNormalized p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P Q hIP D F hact hD f' t' hft' hff htt hproj ((wittCharPFullRelativeCokernelMk p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P Q hIP D F hact hD hproj) z) = (wittCharPFullRelativeCokernelMk p A k C m ρA hA ρC hC N L hN hL f' t' hft' A k ρA hA N hN b s hbs P Q hIP D F hact hD hproj) (wittCharPFullCompatibleRelativeTensorMapNormalized p A k B l C m ρA hA ρC N hN q v a b hba f t P Q hIP f' t' hft' hff htt hproj z) := by
  subst f'
  subst t'
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)))
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) ((wittCharPRestrictedSubring p B l ρB hB M hM).subtype.comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := wittCharPFullRelativeScalarTower p A k B ρA hA N hN f (RingHom.ker a)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (q.comp f))
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) ((wittCharPRestrictedSubring p C m ρC hC L hL).subtype.comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)))
  letI := wittCharPFullRelativeScalarTower p A k C ρA hA N hN (q.comp f) (RingHom.ker b)
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) Q P Q.subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)))
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p C) (WittVector.map (p := p) (q.comp f)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := (q.comp f).toAlgebra
  intro z
  exact wittCharPFullCompatibleRelativeCokernelMap_mk p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P Q hIP D F hact hD hproj z
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFullCompatibleRelativeTensorMapNormalized
#print axioms VasiuICM.wittCharPFullCompatibleRelativeTensorMapNormalized
#check @VasiuICM.wittCharPFullCompatibleRelativeCokernelMapNormalized
#print axioms VasiuICM.wittCharPFullCompatibleRelativeCokernelMapNormalized
#check @VasiuICM.wittCharPFullCompatibleRelativeCokernelMapNormalized_mk
#print axioms VasiuICM.wittCharPFullCompatibleRelativeCokernelMapNormalized_mk
