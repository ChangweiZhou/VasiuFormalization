import sys
sys.path.insert(0, '.')
exec(open('verify2.py').read().split("if __name__")[0])
def Lp(p): return "[" + ", ".join(str(a) for a in ptrim(p)) + "]"
def zwl(z): return f"⟨{Lp(z[0])}, {Lp(z[1])}⟩"
def kvl(K): return "⟨" + ", ".join(zwl(K[i][j]) for i in range(3) for j in range(3)) + "⟩"
def s_expr2(e, U='u', V='v'):
    o = e.op
    if o == 'lit': return f"({e.args[0]}.eval w c {U} {V})"
    if o == 'const':
        n = e.args[0]
        if n.startswith('(zc '): return n[4:-1]
        return f"({n}.eval w c)"
    if o == 'twU': return s_expr2(e.args[0], f"(w * {U})", V)
    if o == 'twV': return s_expr2(e.args[0], U, f"(w * {V})")
    if o == 'neg': return f"(-{s_expr2(e.args[0], U, V)})"
    a, b = s_expr2(e.args[0], U, V), s_expr2(e.args[1], U, V)
    return f"({a} {dict(add='+', sub='-', mul='*')[o]} {b})"
E_ = envs()
# data file
defs = []
docs = dict(X='`X = λ² x`', Y='`Y = λ³ y`', Xn='`Xn` with `X · Xn = Kx`', Dn='`Dn` with `D · Dn = Kd`',
            Zn='`Zn` with `(X - X(Q₀)) · Zn = Kz`', Mmu='the tangent slope numerator (`μ = Mμ/(λ Kμ)`)',
            Mell='the chord slope numerator (`ℓ = Mℓ/(λ Kℓ)`)', Xdbl='`λ² x(2P)`', Ydbl='`λ³ ·` (the `negAddY` of the doubling)')
for nm in ('P', 'Q'):
    env, kap, d1, d2 = E_[nm]
    for key in ('X', 'Y', 'Xn', 'Dn', 'Zn', 'Mmu', 'Mell', 'Xdbl', 'Ydbl'):
        defs.append(f"/-- Point `{nm}`: {docs[key]}. -/\ndef {key}{nm} : KV :=\n  {kvl(env[key + nm])}\n")
    for key, e in zip(('Kx', 'Kd', 'Kz', 'Kmu', 'Kell'), d1['exps'] + d2['exps2']):
        k, a, b, g = e
        defs.append(f"/-- Point `{nm}`: the unit `{key} = 3^{k} c^{a} e^{b} f^{g}`. -/\ndef {key}{nm} : ZW := unitMonomial {k} {a} {b} {g}\n")
header = open('data_header.lean.txt').read()
footer = open('data_footer.lean.txt').read().replace("#print axioms VasiuICM.StandardModularLevelNine.P_dblY\n#print axioms VasiuICM.StandardModularLevelNine.Q_dblY\n", "")
open('/home/user/VasiuFormalization/RequestProject/Vasiu/StandardModularLevelNineData.lean', 'w').write(header + "\n".join(defs) + footer)
# check files
for nm in ('P', 'Q'):
    tgt = 'T = (0,0)' if nm == 'P' else 'Q₀'
    parts = [f"""import RequestProject.Vasiu.StandardModularLevelNineData

/-!
# Level nine: kernel-checked identities for the point `{nm}` (target `{tgt}`)

Generated from the PARI/GP computation recorded in `docs/ITERATION_02_LOG.md`; every identity is
checked by kernel evaluation of normal forms and then transported to an arbitrary commutative
ring in which `ω² + ω + 1 = 0`, `u³ = κ_u`, `v³ = κ_v` hold.  See
`StandardModularLevelNineData` for the notation.
-/

set_option linter.unusedSimpArgs false

namespace VasiuICM
namespace StandardModularLevelNine

open KummerNormalForm
"""]
    m = f"KV.mul ku{nm} kv{nm}"
    for key, (lhs, rhs) in identities(nm).items():
        kl, kr = kv_expr(lhs, m), kv_expr(rhs, m)
        parts.append(f"/-- Kernel check: `{key}` for `{nm}`. -/\ntheorem check_{nm}_{key} :\n    KV.isZero (KV.sub {kl}\n      {kr}) = true := by\n  decide +kernel\n")
        sl, sr = s_expr2(lhs), s_expr2(rhs)
        parts.append(f"""/-- The identity `{key}` for `{nm}`, in any commutative ring where the relations hold. -/
theorem {nm}_{key} {{S : Type*}} [CommRing S] {{w c u v : S}} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = ku{nm}.eval w c) (hv : v ^ 3 = kv{nm}.eval w c) :
    {sl} =
      {sr} := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_{nm}_{key}
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h
""")
    parts.append(f"""end StandardModularLevelNine
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularLevelNine.{nm}_onCurve
#print axioms VasiuICM.StandardModularLevelNine.{nm}_dblY
#print axioms VasiuICM.StandardModularLevelNine.{nm}_eqQy
""")
    open(f'/home/user/VasiuFormalization/RequestProject/Vasiu/StandardModularLevelNineChecks{nm}.lean', 'w').write("\n".join(parts))
print("ok")
