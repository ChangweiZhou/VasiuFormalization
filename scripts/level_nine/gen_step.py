import re, sys
L='/tmp/claude-0/-home-user-VasiuFormalization/2a31717b-0b33-53b8-b80c-bab32249cce9/scratchpad/l9'
R='/home/user/VasiuFormalization/RequestProject/'
lit=lambda f: open(L+'/'+f).read().strip()
OM=re.search(r'def OMEGA : E4 := (.*)', open(R+'Foundations/TripleFormulaChecks.lean').read()).group(1)
add = '''
local infixl:65 " +' " => o5.add
local infixl:70 " *' " => o5.mul

abbrev E5 := List (List (List (List (List Int))))

/-- `ψ₃(X')`. -/
def P3X : E5 := @P3X@
/-- The two `V`-conjugates of `ψ₃(X')`. -/
def C1 : E5 := @C1@
def C2 : E5 := @C2@
/-- The tangent-slope numerator at `P'`. -/
def Mmu : E5 := @MMU@
def kn (n : Int) : E5 := k5 [n]
def cU : E5 := [[[[], [[1]]]]]
def cT : E5 := [[[], [[[1]]]]]
def cAl : E5 := k5 [0, 1]
def psi3O (x : E5) : E5 := kn 3 *' x *' x *' x *' x +' A1 *' A1 *' x *' x *' x +'
  kn 3 *' A1 *' A3 *' x *' x +' kn 3 *' A3 *' A3 *' x
def chiO (x : E5) : E5 := kn 2 *' x *' x *' x *' x *' x *' x +' A1 *' A1 *' x *' x *' x *' x *' x +'
  kn 5 *' A1 *' A3 *' x *' x *' x *' x +' kn 10 *' A3 *' A3 *' x *' x *' x +'
  kn (-1) *' A1 *' A3 *' A3 *' A3 *' x +' kn (-1) *' A3 *' A3 *' A3 *' A3
def psi2sqO (x : E5) : E5 := kn 4 *' x *' x *' x +' A1 *' A1 *' x *' x +' kn 2 *' A1 *' A3 *' x +'
  A3 *' A3
def npolyO (x psi : E5) : E5 := sub5 (x *' psi *' psi) (psi2sqO x *' chiO x)
/-- Horner evaluation of a nested literal inside `o5`. -/
def horner {A : Type} (coef : A → E5) (z : E5) (l : List A) : E5 :=
  List.rec (motive := fun _ => E5) [] (fun c _ acc => coef c +' z *' acc) l
def omegaO (x y : E5) : List (List (List (List Int))) → E5 :=
  horner (horner (horner (horner kn A3) A1) x) y
def OMEGA : List (List (List (List Int))) := @OM@
def L1 : E5 := sub5 (sub5 cT cU) cAl
def DR : E5 := kn 2 *' YR +' A1 *' XR +' A3

theorem check_P3X : o5.isZero (sub5 (psi3O Xp) P3X) = true := by decide +kernel
theorem check_N : o5.isZero (sub5 (npolyO Xp P3X) (XR *' P3X *' P3X)) = true := by
  decide +kernel
theorem check_Om : o5.isZero (sub5 (omegaO Xp Yp OMEGA) (YR *' P3X *' P3X *' P3X)) = true := by
  decide +kernel
theorem check_norm : o5.isZero (sub5 (P3X *' C1 *' C2 *' L1 *' L1 *' L1)
    (kn 729 *' A3 *' A3 *' A3 *' A3 *' A3 *' A3)) = true := by decide +kernel
theorem check_slope : o5.isZero (sub5 (Mmu *' (kn 2 *' Yp +' A1 *' Xp +' A3))
    ((kn 3 *' Xp *' Xp +' kn (-1) *' A1 *' Yp) *' DR)) = true := by decide +kernel
'''
for k,f in [('P3X','P3X.lit'),('C1','c1.lit'),('C2','c2.lit'),('MMU','Mmu.lit')]:
    add = add.replace('@'+k+'@', lit(f))
add = add.replace('@OM@', OM)
s = open(R+'Vasiu/UniformTrisectionData.lean').read()
if 'check_P3X' not in s:
    s = s.replace("\nend\n\nend UniformTrisection", add + "\nend\n\nend UniformTrisection")
open(sys.argv[1],'w').write(s)
