import RequestProject.Audit.Attributes

/-!
# Environment-level semantic gates

This module implements the gates specified in `SEMANTIC_GATE_SPECIFICATION.md`.
Every gate inspects Lean's `Environment`, the elaborated `Expr` type of a
declaration, and — where available — its elaborated proof/definition value.
No gate uses a regular expression over source text as its authority; the only
string-level checks are on *public metadata* (docstrings and registry
payloads), which are themselves the object being audited.

The gates are:

* `G0` public endpoint registry and classification;
* `G1` trivial-model susceptibility;
* `G2` intended-instantiation obligation;
* `G3` semantic `Prop` field detector;
* `G4` hypothesis and evidence usage;
* `G5` discarded computation detector (syntactic, semantic core);
* `G5a` authored discarded-evidence detector (whole project, deduplicated);
* `G6` `rfl` classification;
* `G7` projection-proof disclosure;
* `G8` scope-in-types;
* `G9` source fidelity;
* `G10` axiom hygiene (and, in the runner, reproducibility artefacts);
* `G11` decorative case splits / branch-evidence erasure.

The list above, the runner table `gateRunners`, and the published catalogue
`gateCatalogue` must be kept in agreement by hand: the catalogue identifiers must
be exactly the identifiers the implemented runners are declared to emit, and no
gate may emit an identifier outside that list.  (The former self-consistency
regression in `RequestProject/Audit/GateTests.lean` was retired with the audit
subsystem.)
-/

open Lean Meta

namespace Moonenv

/-- Severity of a gate finding. -/
inductive Severity where
  /-- A violation: the gate run fails. -/
  | error
  /-- An observation that does not fail the run but is displayed. -/
  | warning
  /-- Informational content of the audit report. -/
  | info
  deriving Inhabited, BEq, Repr

/-- Human-readable severity. -/
def Severity.toString : Severity → String
  | .error => "error"
  | .warning => "warning"
  | .info => "info"

instance : ToString Severity := ⟨Severity.toString⟩

/-- A single gate finding. -/
structure Finding where
  /-- The gate identifier, e.g. `"G0"`. -/
  gate : String
  /-- The declaration the finding is about. -/
  decl : Name
  /-- Severity. -/
  severity : Severity
  /-- Explanation. -/
  message : String
  deriving Inhabited

/-- JSON-ish serialization of a finding (hand-rolled to avoid a dependency). -/
def Finding.toJsonString (f : Finding) : String :=
  let esc (s : String) : String :=
    s.foldl (init := "") fun acc c =>
      match c with
      | '"' => acc ++ "\\\""
      | '\\' => acc ++ "\\\\"
      | '\n' => acc ++ "\\n"
      | c => acc.push c
  "{\"gate\": \"" ++ esc f.gate ++ "\", \"decl\": \"" ++ esc f.decl.toString ++
    "\", \"severity\": \"" ++ esc (toString f.severity) ++ "\", \"message\": \"" ++
    esc f.message ++ "\"}"

/-! ## Scope of the gates -/

/-- The semantic core: modules whose structures and declarations are audited at
`error` severity.  Declarations outside this list are still audited, but only at
`warning` severity, so that the burn-down of legacy modules (Phase 3) can be
scheduled without disabling the gates. -/
def coreModules : List Name :=
  [`RequestProject.Conditional.HodgeCoverTheory,
   `RequestProject.Conditional.GoodHodgeCoverData,
   `RequestProject.Conditional.GoodHodgeCoverClassicalCases,
   `RequestProject.Conditional.GoodHodgeCoverFiniteProduct,
   `RequestProject.Conditional.PreabelianCorrectedPassage,
   `RequestProject.MoonenGoodHodgeCoverReductionCore,
   `RequestProject.MoonenGoodHodgeCoverClassicalAdjointCore,
   `RequestProject.MoonenClaim592ActualSourceCore,
   `RequestProject.MoonenClaim592Core,
   `RequestProject.Conditional.AffineAmalgamatedGroup,
   `RequestProject.Conditional.AE3GlobalReductiveClosure,
   `RequestProject.Conditional.VasiuAE3ActualSourceData,
   `RequestProject.Conditional.DerivedCentreReductivity]

/-- Modules excluded from every gate (test fixtures and scratch space). -/
def excludedModulePrefixes : List Name :=
  [`RequestProject.Scratch, `RequestProject.Audit]

/-- Is `m` a project module inside the audited semantic core? -/
def isCoreModule (m : Name) : Bool := coreModules.contains m

/-- The module a declaration was defined in, if known. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some i => env.allImportedModuleNames[i.toNat]?
  | none => none

/-- The declarations defined in an imported module, obtained directly from the
module data (no traversal of the whole environment). -/
def declsInModule (env : Environment) (m : Name) : Array Name := Id.run do
  if m == env.mainModule then
    return env.constants.map₂.foldl (fun acc n _ => acc.push n) #[]
  let names := env.allImportedModuleNames
  for i in [0:names.size] do
    if names[i]! == m then
      return env.header.moduleData[i]!.constNames
  return #[]

/-- Is the declaration excluded from auditing? -/
def isExcluded (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => excludedModulePrefixes.any (fun p => p.isPrefixOf m)
  | none => false

/-! ## Expression utilities -/

/-- All constants occurring in an expression. -/
partial def constsOf (e : Expr) : NameSet :=
  go e {}
where
  go (e : Expr) (acc : NameSet) : NameSet :=
    match e with
    | .const n _ => acc.insert n
    | .app f a => go a (go f acc)
    | .lam _ t b _ => go b (go t acc)
    | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | .proj n _ b => go b (acc.insert n)
    | _ => acc

/-- Strip `n` leading `∀`/`λ` binders from an expression. -/
partial def stripBinders : Nat → Expr → Expr
  | 0, e => e
  | (k+1), .forallE _ _ b _ => stripBinders k b
  | (k+1), .lam _ _ b _ => stripBinders k b
  | (k+1), .mdata _ b => stripBinders (k+1) b
  | _, e => e

/-- The result sort/type of a (possibly dependent) function type. -/
partial def resultType : Expr → Expr
  | .forallE _ _ b _ => resultType b
  | .mdata _ b => resultType b
  | e => e

/-- Is the expression literally the type `Prop`? -/
def isPropSort (e : Expr) : Bool :=
  match e with
  | .sort l => l == levelZero
  | _ => false

/-- Does the expression contain a subterm matching `p`? -/
partial def containsSub (p : Expr → Bool) (e : Expr) : Bool :=
  if p e then true else
  match e with
  | .app f a => containsSub p f || containsSub p a
  | .lam _ t b _ => containsSub p t || containsSub p b
  | .forallE _ t b _ => containsSub p t || containsSub p b
  | .letE _ t v b _ => containsSub p t || containsSub p v || containsSub p b
  | .mdata _ b => containsSub p b
  | .proj _ _ b => containsSub p b
  | _ => false

/-- Is `e` the numeral `5` (raw literal or `OfNat.ofNat`)? -/
def isFive (e : Expr) : Bool :=
  match e with
  | .lit (.natVal 5) => true
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getArg! 1 with
      | .lit (.natVal 5) => true
      | _ => false
    else false

/-- Is `e` a restriction of the form `5 ≤ _`? -/
def isFiveLe (e : Expr) : Bool :=
  (e.isAppOfArity ``LE.le 4 && isFive (e.getArg! 2)) ||
  (e.isAppOfArity ``GE.ge 4 && isFive (e.getArg! 3))

/-! ## Structural analysis of proof terms -/

/-- The head of a term after stripping `λ`s, `mdata` and instantiating nothing:
used by the `rfl` and projection gates. -/
partial def bodyAfterLambdas : Expr → Expr
  | .lam _ _ b _ => bodyAfterLambdas b
  | .mdata _ b => bodyAfterLambdas b
  | e => e

/-- Is the value of a declaration a definitional-equality proof? -/
def isRflProof (v : Expr) : Bool :=
  let b := bodyAfterLambdas v
  match b.getAppFn with
  | .const n _ => n == ``rfl || n == ``Eq.refl || n == ``Iff.refl || n == ``HEq.refl
  | _ => false

/-- Is the value of a declaration a projection or a chain of projections
applied to an argument (possibly after `λ`s)? -/
def isProjectionProof (env : Environment) (v : Expr) : Option Name :=
  let b := bodyAfterLambdas v
  match b with
  | .proj s _ _ => some s
  | _ =>
    match b.getAppFn with
    | .const n _ =>
      match env.getProjectionFnInfo? n with
      | some _ => some n
      | none => none
    | _ => none

/-- A binding `x := v` inside `b` is *discarded* when the bound variable does
not occur in `b` **and** the value `v` was not inlined into `b` either.  The
second condition matters because Lean's `let` tactic frequently zeta-expands its
value during elaboration: such a binding duplicates a computation rather than
throwing it away. -/
def isDiscardedBinding (v : Expr) (b : Expr) : Bool :=
  if b.hasLooseBVar 0 then false
  else
    let b0 := b.lowerLooseBVars 1 1
    !containsSub (fun e => e == v) b0

/-- Occurrences of a discarded computation inside a term:
`let x := v; b`, `(fun x => b) v` and `letFun v (fun x => b)` where `x` does not
occur in `b` and `v` does not occur in `b`. -/
partial def discardedComputations (e : Expr) : Array String :=
  go e #[]
where
  go (e : Expr) (acc : Array String) : Array String :=
    let acc :=
      match e with
      | .letE n _ v b _ =>
        if isDiscardedBinding v b then acc.push s!"unused `let {n}`" else acc
      | .app (.lam n _ b _) v =>
        if isDiscardedBinding v b then acc.push s!"unused `have/λ {n}`" else acc
      | _ =>
        if e.isAppOfArity ``letFun 4 then
          match e.getArg! 3, e.getArg! 2 with
          | .lam n _ b _, v =>
            if isDiscardedBinding v b then acc.push s!"unused `have {n}`" else acc
          | _, _ => acc
        else acc
    match e with
    | .app f a => go a (go f acc)
    | .lam _ t b _ => go b (go t acc)
    | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | .proj _ _ b => go b acc
    | _ => acc

/-! ## Registry helpers -/

/-- The classifications attached to `decl`. -/
def classificationsOf (env : Environment) (decl : Name) : List String :=
  classificationKinds.filter (fun k => hasKind env k decl)

/-- The public endpoints of the repository. -/
def publicEndpoints (env : Environment) : Array Name :=
  (entriesOfKind env "public_endpoint").map (·.decl)

/-- Does `decl` have a registered intended instance? -/
def hasIntendedInstance (env : Environment) (decl : Name) : Bool :=
  (entriesOfKind env "intended_instance").any (fun e => e.arg == decl.toString)

/-- Does `decl` have a registered trivial-model certificate? -/
def hasTrivialModel (env : Environment) (decl : Name) : Bool :=
  (entriesOfKind env "trivial_model").any (fun e => e.arg == decl.toString)

/-- The structures registered as abstract semantic signatures. -/
def semanticSignatures (env : Environment) : Array Name :=
  (entriesOfKind env "semantic_signature").map (·.decl)

/-- Does the type of `decl` mention a registered semantic signature? -/
def usesSemanticSignature (env : Environment) (type : Expr) : Bool :=
  let cs := constsOf type
  (semanticSignatures env).any (fun s => cs.contains s)

/-! ## Gate G0 — public endpoint registry -/

/-- Public metadata phrases a blueprint endpoint may not use. -/
def forbiddenBlueprintPhrases : List String :=
  ["is proved", "is now proved", "fully proved", "resolves Moonen",
   "resolved", "unconditionally", "complete proof of Vasiu"]

/-- Gate G0: exactly one classification per public endpoint, no conflicting
classifications, and no blueprint endpoint advertised as proved. -/
def gateG0 : CoreM (Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  for ep in publicEndpoints env do
    if env.find? ep |>.isNone then
      out := out.push ⟨"G0", ep, .error, "registered endpoint does not exist in the environment"⟩
      continue
    match classificationsOf env ep with
    | [] => out := out.push ⟨"G0", ep, .error,
        "public endpoint carries no classification (blueprint/verified/external/toy)"⟩
    | [c] =>
      out := out.push ⟨"G0", ep, .info, s!"classification: {c}"⟩
      if c == "blueprint_endpoint" then
        if let some doc ← findDocString? env ep then
          for phrase in forbiddenBlueprintPhrases do
            if (doc.splitOn phrase).length > 1 then
              out := out.push ⟨"G0", ep, .error,
                s!"blueprint endpoint's public metadata claims: \"{phrase}\""⟩
    | cs => out := out.push ⟨"G0", ep, .error,
        s!"conflicting classifications: {cs}"⟩
  -- classifications on declarations that are not registered as public endpoints
  for k in classificationKinds do
    for e in entriesOfKind env k do
      if k == "toy_instance" then
        if hasKind env "public_endpoint" e.decl then
          out := out.push ⟨"G0", e.decl, .error,
            "a toy instance may not also be registered as a public endpoint"⟩
        else
          out := out.push ⟨"G0", e.decl, .info,
            "toy instance (not a Shimura-theoretic instantiation; never upgrades an endpoint)"⟩
      else if !(hasKind env "public_endpoint" e.decl) then
        out := out.push ⟨"G0", e.decl, .error,
          s!"declaration classified `{k}` but not registered as a public endpoint"⟩
  return out

/-! ## Gates G1 and G2 — trivial-model susceptibility and intended instances -/

/-- Minimum linkage of a registered model/instance certificate `c` for the
endpoint `E`: `c` must exist, must be a proposition, and the constant `E` must
occur in the *elaborated value* of `c`, so that the certificate genuinely
invokes the endpoint it advertises.

This is deliberately weak: it proves only that the endpoint is exercised, never
that the model is semantically correct.  A certificate such as
`theorem fake : True := trivial` tagged for an unrelated endpoint fails it. -/
def certificateLinkage (kind : String) (gate : String) (cert target : Name) :
    MetaM (Array Finding) := do
  let env ← getEnv
  let some ci := env.find? cert |
    return #[⟨gate, cert, .error, s!"registered {kind} does not exist in the environment"⟩]
  let mut out : Array Finding := #[]
  let isProposition ← (try isProp ci.type catch _ => pure false)
  if !isProposition then
    out := out.push ⟨gate, cert, .error,
      s!"registered {kind} for `{target}` is not a proposition; a certificate must be a proved statement"⟩
  match (ci.value? (allowOpaque := true)) with
  | none =>
    out := out.push ⟨gate, cert, .error,
      s!"registered {kind} for `{target}` has no elaborated value"⟩
  | some v =>
    if (constsOf v).contains target then
      out := out.push ⟨gate, cert, .info,
        s!"{kind} invokes `{target}` in its elaborated value"⟩
    else
      out := out.push ⟨gate, cert, .error,
        s!"registered {kind} does not invoke `{target}`: the constant does not occur in its elaborated value"⟩
  return out

/-- Gate G1/G2: an endpoint quantified over an uninstantiated semantic signature
may only be classified `blueprint`; a registered trivial model forbids anything
stronger than `blueprint`; `verified_endpoint` over a semantic signature
requires a registered intended instance; and every registered trivial-model
certificate or intended instance must genuinely invoke its endpoint
(`certificateLinkage`). -/
def gateG1G2 : MetaM (Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  for ep in publicEndpoints env do
    let some ci := env.find? ep | continue
    let cls := classificationsOf env ep
    let signature := usesSemanticSignature env ci.type
    let intended := hasIntendedInstance env ep
    let trivial := hasTrivialModel env ep
    if signature then
      out := out.push ⟨"G1", ep, .info, "statement is quantified over a registered semantic signature"⟩
      if !intended && cls != ["blueprint_endpoint"] && cls != [] then
        out := out.push ⟨"G1", ep, .error,
          "endpoint over an uninstantiated semantic signature must be classified `blueprint_endpoint`"⟩
      if !trivial then
        out := out.push ⟨"G1", ep, .warning,
          "no trivial-model certificate is registered for this endpoint yet"⟩
    if trivial then
      if cls == ["blueprint_endpoint"] then
        out := out.push ⟨"G1", ep, .info,
          "trivial-model certificate registered; blueprint classification is honest but incomplete"⟩
      else
        out := out.push ⟨"G1", ep, .error,
          s!"a trivial model inhabits this endpoint's signatures, so classification {cls} is too strong"⟩
    if cls == ["verified_endpoint"] && signature && !intended then
      out := out.push ⟨"G2", ep, .error,
        "`verified_endpoint` over a semantic signature requires a registered `moonenv_intended_instance`"⟩
  -- intended instances must point at existing endpoints
  for e in entriesOfKind env "intended_instance" do
    let target := e.arg.toName
    if !(publicEndpoints env).contains target then
      out := out.push ⟨"G2", e.decl, .error,
        s!"intended instance refers to `{e.arg}`, which is not a registered public endpoint"⟩
    else
      out := out ++ (← certificateLinkage "intended instance" "G2" e.decl target)
  for e in entriesOfKind env "trivial_model" do
    let target := e.arg.toName
    if !(publicEndpoints env).contains target then
      out := out.push ⟨"G1", e.decl, .error,
        s!"trivial model refers to `{e.arg}`, which is not a registered public endpoint"⟩
    else
      out := out ++ (← certificateLinkage "trivial-model certificate" "G2" e.decl target)
  return out

/-! ## Gate G3 — semantic `Prop` field detector -/

/-- Field-name prefixes that indicate a caller-selected semantic predicate. -/
def semanticFieldPrefixes : List String := ["Is", "Has"]

/-- Analyse a single structure for semantic proposition fields. -/
def analyzeStructure (env : Environment) (S : Name) : Array (String × String) := Id.run do
  let some _ := env.find? S | return #[]
  if !isStructure env S then return #[]
  let fields := getStructureFields env S
  let mut bareProps : Array Name := #[]
  let mut out : Array (String × String) := #[]
  for f in fields do
    let projName := S ++ f
    let some ci := env.find? projName | continue
    let numParams :=
      match env.getProjectionFnInfo? projName with
      | some info => info.numParams
      | none => 0
    let fieldTy := stripBinders (numParams + 1) ci.type
    if isPropSort fieldTy then
      bareProps := bareProps.push f
      out := out.push ("bare-Prop", s!"field `{f}` is a bare `Prop`: its meaning is chosen by the caller")
    else
      -- a witness of a previously declared bare `Prop` field
      let mentionsBare := bareProps.any fun g =>
        containsSub (fun e =>
          match e with
          | .proj s i _ => s == S && (getStructureFields env S)[i]? == some g
          | .const n _ => n == S ++ g
          | _ => false) fieldTy
      if mentionsBare then
        out := out.push ("prop-witness-pair",
          s!"field `{f}` is a witness of a bare `Prop` field of the same structure")
      else if isPropSort (resultType fieldTy) && fieldTy.isForall then
        let s := f.toString
        if semanticFieldPrefixes.any (fun p => s.startsWith p) then
          out := out.push ("semantic-predicate",
            s!"field `{f}` defines a named semantic predicate as a structure parameter")
  return out

/-- Gate G3: bare `Prop` fields, proposition/witness pairs and caller-selected
semantic predicates in structures, unless a justification is registered. -/
def gateG3Modules (ms : List Name) : CoreM (Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  for m in ms do
    for n in declsInModule env m do
      if !isStructure env n then continue
      let findings := analyzeStructure env n
      if findings.isEmpty then continue
      let justified := hasKind env "semantic_field_justification" n
      for (kind, msg) in findings do
        let sev := if justified then Severity.info else Severity.error
        out := out.push ⟨"G3", n, sev, s!"[{kind}] {msg}"⟩
      if justified then
        for j in payloads env "semantic_field_justification" n do
          out := out.push ⟨"G3", n, .info, s!"justification: {j}"⟩
  return out

/-- Gate G3 over the semantic core. -/
def gateG3 : CoreM (Array Finding) := gateG3Modules coreModules

/-! ## Gate G4 — hypothesis and evidence usage -/

/-- Gate G4: explicit arguments of a public endpoint that do not occur in its
elaborated value.  Instance-implicit and type arguments are not reported.  A
finding is an error exactly when the argument is registered
`moonenv_load_bearing`. -/
def gateG4 : MetaM (Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  for ep in publicEndpoints env do
    let some ci := env.find? ep | continue
    let some val := (ci.value? (allowOpaque := true)) | continue
    let loadBearing := payloads env "load_bearing" ep
    let unused ← lambdaTelescope val fun xs body => do
      let mut unused : Array (Name × BinderInfo) := #[]
      for x in xs do
        let decl ← x.fvarId!.getDecl
        if decl.binderInfo == .instImplicit then continue
        let others := xs.filter (· != x)
        let used := body.containsFVar x.fvarId! ||
          (← others.anyM fun y => do
            let d ← y.fvarId!.getDecl
            return d.type.containsFVar x.fvarId!)
        if !used then unused := unused.push (decl.userName, decl.binderInfo)
      return unused
    for (n, bi) in unused do
      let isLoadBearing := loadBearing.contains n.toString
      let sev := if isLoadBearing then Severity.error else Severity.warning
      let extra := if isLoadBearing then " (registered `moonenv_load_bearing`)" else ""
      out := out.push ⟨"G4", ep, sev,
        s!"argument `{n}` ({repr bi}) does not occur in the elaborated value{extra}"⟩
    for n in loadBearing do
      if !(unused.any fun (m, _) => m.toString == n) then
        out := out.push ⟨"G4", ep, .info, s!"load-bearing argument `{n}` is used"⟩
  return out

/-! ## Gate G5 — discarded computation detector -/

/-- The suppression payload of a declaration registered `moonenv_discarded_ok`,
rendered for inclusion in a gate message.  Empty when the declaration carries no
justification.  Every attached reason is printed. -/
def suppressionSuffix (env : Environment) (n : Name) : String :=
  let reasons := payloads env "discarded_ok" n
  if reasons.isEmpty then ""
  else reasons.foldl (init := "\nsuppressed authored-discarded finding:")
    (fun acc r => acc ++ "\n" ++ r)

/-- Gate G5: `have`/`let` bindings whose value is discarded. -/
def gateG5Modules (ms : List Name) : CoreM (Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  let suppressed := fun (n : Name) => hasKind env "discarded_ok" n
  for ep in publicEndpoints env do
    let some ci := env.find? ep | continue
    let some val := (ci.value? (allowOpaque := true)) | continue
    for msg in discardedComputations val do
      let sev := if suppressed ep then Severity.info else Severity.error
      out := out.push ⟨"G5", ep, sev, s!"discarded computation: {msg}" ++ suppressionSuffix env ep⟩
  for m in ms do
    for n in declsInModule env m do
      if hasKind env "public_endpoint" n then continue
      let some ci := env.find? n | continue
      let some val := (ci.value? (allowOpaque := true)) | continue
      for msg in discardedComputations val do
        let sev := if suppressed n then Severity.info else Severity.warning
        out := out.push ⟨"G5", n, sev, s!"discarded computation: {msg}" ++ suppressionSuffix env n⟩
  return out

/-- Gate G5 over the semantic core. -/
def gateG5 : CoreM (Array Finding) := gateG5Modules coreModules

/-! ### Gate G5a — *authored* discarded evidence

`discardedComputations` is deliberately syntactic and therefore reports every
constant-function beta redex and every zeta-expanded elaborator artefact.  Run
over the whole repository it produces tens of thousands of findings, of which
over 97% are elaboration noise (hygienic binders introduced by `simp`,
`decide`, matrix literals, `Finset.sum` congruence, and so on), and the
remainder is multiply counted because a single source `have` may be duplicated
many times in the elaborated term.

### Meta safety

The refinement below has to know the *type* of a bound value, and types are a
`MetaM` notion.  Because the traversal descends under binders, the naive
implementation applies `inferType` to expressions with loose bound variables,
which makes Lean's `whnfEasyCases` panic.  `PendingBinder`,
`withPendingTelescope` and `propTypeOf?` below exist solely to make that
impossible.

`authoredDiscardedEvidence` is the load-bearing refinement.  A finding is kept
only when

* the binder carries a user-written name (no macro scopes, not internal), so it
  corresponds to a `have`/`let`/`set ... with` the author typed; and
* the bound value is a proof (its type is a `Prop`), so the finding is genuinely
  *evidence* that was computed and then erased, rather than a discarded
  data-level abbreviation.

Findings are deduplicated by the key

```text
(declaration, binder name, hash of the bound proof term, hash of its type)
```

(see `authoredDiscardedEvidence`, whose entries carry the fingerprint).  The
resulting number is a count of **deduplicated authored-binder classes**, and is
used only as a conservative proxy for the number of source sites; it is *not*
claimed to be an exact source-site count.  The two residual inaccuracies are:

* *merging*: two distinct source `have`s in one declaration that share a binder
  name **and** elaborate to structurally identical proofs of identical types
  collapse to one class (an undercount);
* *splitting*: one source `have` that the elaborator duplicates at different
  instantiations produces terms with different hashes and is then counted once
  per instantiation (an overcount).

`Expr.hash` is a structural fingerprint, so distinct keys may in principle
collide; a collision can only merge two classes, never invent one.

## Totality (panic freedom)

The traversal descends *under binders*, so a candidate value `v` generally
contains loose bound variables.  A `MetaM` routine — `inferType`, `whnf`,
`isProp`, anything performing typeclass resolution — may **never** be applied
to such an expression: doing so aborts inside `Lean.Meta.whnfEasyCases` with

```text
PANIC at Lean.Meta.whnfEasyCases ...: loose bvar in expression
```

which is exactly the defect recorded in `SEMANTIC_GATE_PANIC_AUDIT.md`.  The
implementation below is therefore *total on arbitrary environment
expressions*:

* the traversal carries the enclosing binders as `PendingBinder`s;
* a candidate whose value is closed is typed directly;
* a candidate whose value has loose bound variables is typed only after the
  enclosing telescope has been materialised as genuine local declarations by
  `withPendingTelescope`, so the expression handed to `inferType` is closed and
  its local context is the right one;
* `Expr.hasLooseBVars` is checked once more immediately before every `MetaM`
  call, as a hard safety net: if anything is still open the candidate is
  skipped (a documented incompleteness) instead of panicking.

The gate may therefore be incomplete; it is never partial. -/
/-- One binder the Gate G5a traversal has descended under but has *not* yet
materialised as a local declaration: its name, its binder information, its type
(whose de Bruijn indices refer to the earlier entries of the telescope) and,
for a `let` binder, its value. -/
structure PendingBinder where
  /-- The binder name. -/
  name : Name
  /-- The binder information (explicit, implicit, instance-implicit, …). -/
  info : BinderInfo
  /-- The binder type, relative to the earlier entries of the telescope. -/
  type : Expr
  /-- For a `let` binder, its value; `none` for a `λ`/`∀` binder. -/
  value? : Option Expr

/-- Materialise a pending telescope as genuine local declarations, in order,
and run `k` on the corresponding local constants.

Every type (and every `let` value) is instantiated with the local constants of
the earlier entries *before* it is handed to `withLocalDecl`/`withLetDecl`, so
no `MetaM` routine ever sees an expression with loose bound variables.  This is
the proper telescope discipline required by `SEMANTIC_GATE_PANIC_AUDIT.md`. -/
def withPendingTelescope {α : Type} :
    List PendingBinder → Array Expr → (Array Expr → MetaM α) → MetaM α
  | [], xs, k => k xs
  | b :: rest, xs, k => do
      let ty := b.type.instantiateRev xs
      match b.value? with
      | some v => withLetDecl b.name ty (v.instantiateRev xs) fun x =>
          withPendingTelescope rest (xs.push x) k
      | none => withLocalDecl b.name b.info ty fun x =>
          withPendingTelescope rest (xs.push x) k

/-- The type of `v` when `v` is a *proof* (its type is a proposition), and
`none` otherwise — including when the type cannot be computed safely.

`v` is an arbitrary subterm of an environment expression and may contain loose
bound variables referring to `ctx`.  It is therefore typed inside the
materialised telescope `withPendingTelescope ctx`, after instantiation; the
resulting type is abstracted again over the telescope, so that the fingerprint
derived from it is independent of the freshly generated local constants and
remains comparable across runs.  `Expr.hasLooseBVars` guards every `MetaM`
call: an expression that is still open after instantiation is skipped rather
than passed to `inferType`. -/
def propTypeOf? (ctx : Array PendingBinder) (v : Expr) : MetaM (Option Expr) := do
  let typeIfProof (w : Expr) : MetaM (Option Expr) := do
    if w.hasLooseBVars then return none
    let some t ← (try pure (some (← inferType w)) catch _ => pure none) | return none
    if t.hasLooseBVars then return none
    let some isProof ← (try pure (some (← isProp t)) catch _ => pure none) | return none
    if isProof then return some t else return none
  if !v.hasLooseBVars then
    typeIfProof v
  else
    withPendingTelescope ctx.toList #[] fun xs => do
      match ← typeIfProof (v.instantiateRev xs) with
      | none => return none
      | some t => return some (t.abstract xs)

/-- The authored, proof-typed discarded bindings of `e`, each with its binder
name, its kind (`let`/`have`) and its deduplication fingerprint.  `ctx` is the
telescope of binders `e` sits under (empty at the top level of a declaration
value); see the section documentation above for the criterion and for the
panic-freedom discipline. -/
partial def authoredDiscardedEvidence (ctx : Array PendingBinder) (e : Expr) :
    MetaM (Array (Name × String × String)) := do
  let report (n : Name) (v b : Expr) (kind : String) :
      MetaM (Array (Name × String × String)) := do
    if n.hasMacroScopes || n.isInternal then return #[]
    if !(isDiscardedBinding v b) then return #[]
    let some t ← propTypeOf? ctx v | return #[]
    return #[(n, kind, s!"{n}|{v.hash}|{t.hash}")]
  let here : Array (Name × String × String) ←
    match e with
    | .letE n _ v b _ => report n v b "let"
    | .app (.lam n _ b _) v => report n v b "have"
    | _ =>
      if e.isAppOfArity ``letFun 4 then
        match e.getArg! 3, e.getArg! 2 with
        | .lam n _ b _, v => report n v b "have"
        | _, _ => pure #[]
      else pure #[]
  match e with
  | .app f a =>
      return here ++ (← authoredDiscardedEvidence ctx f) ++ (← authoredDiscardedEvidence ctx a)
  | .lam n t b bi =>
      return here ++ (← authoredDiscardedEvidence ctx t)
        ++ (← authoredDiscardedEvidence (ctx.push ⟨n, bi, t, none⟩) b)
  | .forallE n t b bi =>
      return here ++ (← authoredDiscardedEvidence ctx t)
        ++ (← authoredDiscardedEvidence (ctx.push ⟨n, bi, t, none⟩) b)
  | .letE n t v b _ =>
      return here ++ (← authoredDiscardedEvidence ctx t) ++ (← authoredDiscardedEvidence ctx v)
        ++ (← authoredDiscardedEvidence (ctx.push ⟨n, .default, t, some v⟩) b)
  | .mdata _ b => return here ++ (← authoredDiscardedEvidence ctx b)
  | .proj _ _ b => return here ++ (← authoredDiscardedEvidence ctx b)
  | _ => return here

/-- Every project module in scope for the widened Gate G5a: all
`RequestProject.*` modules except the scratch space and the audit framework
itself. -/
def projectModules (env : Environment) : List Name :=
  env.allImportedModuleNames.toList.filter fun m =>
    (`RequestProject).isPrefixOf m &&
      !excludedModulePrefixes.any (fun p => p.isPrefixOf m)

/-- Gate G5a: authored, proof-typed discarded evidence over `ms`, one finding
per deduplicated authored-binder class (binder name together with the
fingerprint of the bound proof and of its type; see
`authoredDiscardedEvidence`).  Error severity inside the semantic core or on a
public endpoint, warning severity elsewhere, `info` when the declaration is
registered `discarded_ok`. -/
def gateG5AuthoredModules (ms : List Name) : MetaM (Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  for m in ms do
    for n in declsInModule env m do
      let some ci := env.find? n | continue
      let some val := (ci.value? (allowOpaque := true)) | continue
      let hits ← authoredDiscardedEvidence #[] val
      let mut seen : Array String := #[]
      let reasons := payloads env "discarded_ok" n
      for (b, kind, key) in hits do
        if seen.contains key then continue
        seen := seen.push key
        let base := s!"authored discarded evidence: `{kind} {b}` is proved and never used"
        if reasons.isEmpty then
          let sev :=
            if isCoreModule m || hasKind env "public_endpoint" n then Severity.error
            else Severity.warning
          out := out.push ⟨"G5a", n, sev, base⟩
        else
          -- A registered `moonenv_discarded_ok` justification downgrades the
          -- finding to informational, but the *reason* must travel with it:
          -- a suppressed finding without its payload is indistinguishable
          -- from a silently disabled gate.
          out := out.push ⟨"G5a", n, .info, base ++ suppressionSuffix env n⟩
  return out

/-! ## Gates G6 and G7 — `rfl` classification and projection disclosure -/

/-- The permitted disclosure kinds of Gate G7. -/
def projectionKinds : List String :=
  ["adapter", "interface projection", "packaging theorem", "mathematical theorem"]

/-- Gate G6/G7: definitional-equality proofs and projection proofs of public
endpoints must be disclosed. -/
def gateG6G7 : CoreM (Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  for ep in publicEndpoints env do
    let some ci := env.find? ep | continue
    let some val := (ci.value? (allowOpaque := true)) | continue
    if isRflProof val then
      if hasKind env "rfl_whitelist" ep then
        for r in payloads env "rfl_whitelist" ep do
          out := out.push ⟨"G6", ep, .info, s!"definitional-equality proof, whitelisted: {r}"⟩
      else
        out := out.push ⟨"G6", ep, .error,
          "public endpoint is proved by definitional equality but is not registered `moonenv_rfl_whitelist`"⟩
    match isProjectionProof env val with
    | some src =>
      let kinds := payloads env "projection_adapter" ep
      if kinds.isEmpty then
        out := out.push ⟨"G7", ep, .error,
          s!"proof is a projection/field application of `{src}` but no `moonenv_projection_adapter` disclosure is registered"⟩
      else
        for k in kinds do
          if projectionKinds.contains k then
            out := out.push ⟨"G7", ep, .info, s!"projection proof of `{src}`, disclosed as: {k}"⟩
          else
            out := out.push ⟨"G7", ep, .error,
              s!"projection disclosure `{k}` is not one of {projectionKinds}"⟩
    | none =>
      if !(payloads env "projection_adapter" ep).isEmpty then
        out := out.push ⟨"G7", ep, .warning,
          "declared a projection adapter, but the elaborated value is not a projection"⟩
  return out

/-! ## Gate G8 — scope-in-types -/

/-- Expressions to search when checking that a scope restriction lives in the
statement: the type itself, the values of the definitions it mentions, and the
field types of the structures it mentions. -/
def scopeSearchSpace (env : Environment) (type : Expr) : Array Expr := Id.run do
  let mut acc : Array Expr := #[type]
  for c in (constsOf type).toList do
    match env.find? c with
    | some (.defnInfo d) => acc := acc.push d.value
    | _ => pure ()
    if isStructure env c then
      for f in getStructureFields env c do
        match env.find? (c ++ f) with
        | some ci => acc := acc.push ci.type
        | none => pure ()
  return acc

/-- Gate G8: registered scope restrictions must occur in the statement. -/
def gateG8 : CoreM (Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  for ep in publicEndpoints env do
    let some ci := env.find? ep | continue
    let space := scopeSearchSpace env ci.type
    if hasKind env "scope_five_le_p" ep then
      if space.any (containsSub isFiveLe) then
        out := out.push ⟨"G8", ep, .info, "scope `5 ≤ p` occurs in the statement"⟩
      else
        out := out.push ⟨"G8", ep, .error,
          "required scope restriction `5 ≤ p` does not occur in the statement"⟩
    for c in payloads env "scope_const" ep do
      let target := c.toName
      if space.any (fun e => (constsOf e).contains target) then
        out := out.push ⟨"G8", ep, .info, s!"scope constant `{c}` occurs in the statement"⟩
      else
        out := out.push ⟨"G8", ep, .error,
          s!"required scope constant `{c}` does not occur in the statement"⟩
  return out

/-! ## Gate G9 — source fidelity -/

/-- Gate G9: every public endpoint needs a source record with a permitted
transcription status; `verbatim` is refused while Moonen's §5 primary text is
absent from the repository. -/
def gateG9 : CoreM (Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  for ep in publicEndpoints env do
    let recs := payloads env "source_record" ep
    if recs.isEmpty then
      out := out.push ⟨"G9", ep, .error, "public endpoint has no `moonenv_source_record`"⟩
    for r in recs do
      let parts := (r.splitOn "|").map (fun s => s.trimAscii.toString)
      match parts with
      | [doc, sec, fid] =>
        if !fidelityStatuses.contains fid then
          out := out.push ⟨"G9", ep, .error,
            s!"transcription status `{fid}` is not one of {fidelityStatuses}"⟩
        else if fid == "verbatim" && !moonenPrimaryTextAvailable then
          out := out.push ⟨"G9", ep, .error,
            "status `verbatim` is not permitted: Moonen §5 primary text is not in the repository"⟩
        else
          out := out.push ⟨"G9", ep, .info, s!"source: {doc}, {sec}, transcription: {fid}"⟩
      | _ =>
        out := out.push ⟨"G9", ep, .error, s!"malformed source record: {r}"⟩
  return out

/-! ## Gate G11 — decorative case splits

Gate G11 opens motives and branch bodies, which are exactly the expressions in
which loose bound variables abound.  It is therefore implemented as a **purely
syntactic `Expr` traversal**: `stripLambdas`, `stripForalls`,
`motiveConclusionIsUniform` and `branchSkeleton` use only `Expr.hasLooseBVar`
and `Expr.lowerLooseBVars`, and the single `MetaM` operation the gate performs,
`Lean.Meta.getMatcherInfo?`, is an `Environment` lookup on a *constant name*,
not an operation on an expression.  No `inferType`, `whnf`, `forallTelescope`
or typeclass-sensitive routine is applied to a branch or motive fragment, so
the gate cannot reproduce the `whnfEasyCases` panic of
`SEMANTIC_GATE_PANIC_AUDIT.md`.  `caseAnalysisOf?` additionally refuses to
analyse an application whose head is not a constant, i.e. it never inspects an
application headed by a loose bound variable. -/

/-- Strip every leading `λ` (and `mdata`) from `e`, returning the number of
binders removed together with the body. -/
partial def stripLambdas (e : Expr) (k : Nat := 0) : Nat × Expr :=
  match e with
  | .lam _ _ b _ => stripLambdas b (k + 1)
  | .mdata _ b => stripLambdas b k
  | e => (k, e)

/-- Strip every leading `∀` (and `mdata`) from `e`, returning the number of
binders removed together with the conclusion. -/
partial def stripForalls (e : Expr) (k : Nat := 0) : Nat × Expr :=
  match e with
  | .forallE _ _ b _ => stripForalls b (k + 1)
  | .mdata _ b => stripForalls b k
  | e => (k, e)

/-- Is the *conclusion* of a case-analysis motive independent of the
discriminant and its indices?

The motive of a `cases` tactic typically has the shape
`fun t => (c = t) → C`, i.e. it depends on the discriminant only through a
branch-local equation.  What matters for Gate G11 is that the conclusion `C`
reached after all the hypotheses — the type the branch bodies actually inhabit
once their binders are stripped — does not mention the motive's parameters. -/
def motiveConclusionIsUniform (motive : Expr) : Bool :=
  let (k, body) := stripLambdas motive
  let (j, concl) := stripForalls body
  (List.range k).all fun i => !concl.hasLooseBVar (j + i)

/-- The *branch skeleton* of a case alternative: its body with its own binders
removed, provided none of those binders occurs in the body.  `none` means the
branch genuinely uses branch-local data or evidence.

The outer de Bruijn indices are lowered so that skeletons of alternatives with
different numbers of binders are directly comparable. -/
def branchSkeleton (alt : Expr) : Option Expr :=
  let (k, body) := stripLambdas alt
  if (List.range k).any (fun i => body.hasLooseBVar i) then none
  else some (body.lowerLooseBVars k k)

/-- If `e` is a case analysis — an application of a `match` auxiliary, of a
recursor, or of `I.casesOn` — with at least two branches, return the motive
together with the branch alternatives. -/
def caseAnalysisOf? (e : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let env ← getEnv
  let .const c _ := e.getAppFn | return none
  let args := e.getAppArgs
  let pick (motive start n : Nat) : Option (Expr × Array Expr) :=
    if n ≥ 2 && args.size ≥ start + n && motive < args.size then
      some (args[motive]!, args.extract start (start + n))
    else none
  if let some mi ← Lean.Meta.getMatcherInfo? c then
    return pick mi.numParams (mi.numParams + 1 + mi.numDiscrs) mi.numAlts
  match env.find? c with
  | some (.recInfo v) => return pick v.numParams (v.numParams + v.numMotives) v.numMinors
  | _ =>
    match c with
    | .str I "casesOn" =>
      match env.find? I with
      | some (.inductInfo v) =>
        return pick v.numParams (v.numParams + 1 + v.numIndices + 1) v.ctors.length
      | _ => return none
    | _ => return none

/-- Occurrences of a *decorative* case split inside a term.

A case analysis is reported when

* the conclusion of its motive is uniform in the discriminant and its indices
  (`motiveConclusionIsUniform`), so every branch inhabits the same type and the
  case analysis could be replaced by any single branch; and
* every branch discards all of its branch-local binders (no branch-local
  hypothesis occurs in the branch body); and
* the resulting branch skeletons are all syntactically (hence α-)equal, so all
  branches invoke the same theorem with the same surviving arguments.

This is deliberately conservative: it is a sufficient criterion for the case
split carrying no proof-theoretic weight, not a complete semantic equivalence
checker.  Branches that differ only up to definitional unfolding, or that use
their evidence only through a proof-irrelevant coercion, are not reported. -/
partial def decorativeCaseSplits (e : Expr) : MetaM (Array String) := do
  let mut out : Array String := #[]
  if let some (motive, alts) ← caseAnalysisOf? e then
    if motiveConclusionIsUniform motive then
      let skels := alts.map branchSkeleton
      if skels.all Option.isSome then
        let bs := skels.filterMap id
        if h : 0 < bs.size then
          if bs.all (fun b => b == bs[0]) then
            let head :=
              match bs[0].getAppFn with
              | .const n _ => n.toString
              | _ => "the same term"
            out := out.push
              s!"{alts.size} branches all reduce to `{head}` with no branch-local hypothesis used"
  let rec sub (e : Expr) : MetaM (Array String) := decorativeCaseSplits e
  match e with
  | .app f a => return out ++ (← sub f) ++ (← sub a)
  | .lam _ t b _ => return out ++ (← sub t) ++ (← sub b)
  | .forallE _ t b _ => return out ++ (← sub t) ++ (← sub b)
  | .letE _ t v b _ => return out ++ (← sub t) ++ (← sub v) ++ (← sub b)
  | .mdata _ b => return out ++ (← sub b)
  | .proj _ _ b => return out ++ (← sub b)
  | _ => return out

/-- Gate G11: the elaborated proof of a public endpoint may not contain a
decorative case split — a case analysis whose motive has a uniform conclusion
and whose branches all erase their branch-local evidence and end in the same
term.  See
`decorativeCaseSplits` for the exact (deliberately conservative) criterion, and
`AUDIT/claim592_erasure.md` for the manual precedent this gate automates. -/
def gateG11 : MetaM (Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  for ep in publicEndpoints env do
    let some ci := env.find? ep | continue
    let some val := (ci.value? (allowOpaque := true)) | continue
    for msg in (← decorativeCaseSplits val) do
      let sev := if hasKind env "discarded_ok" ep then Severity.info else Severity.error
      out := out.push ⟨"G11", ep, sev, s!"decorative case split: {msg}"⟩
  return out

/-! ## Gate G10 — axiom report -/

/-- Foundational axioms a public endpoint may depend on.  `Lean.ofReduceBool` and
`Lean.trustCompiler` (compiler-trusting `native_decide`) are deliberately not
permitted; no module in `RequestProject` uses them (`decide +kernel` adds no axiom). -/
def permittedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- The axiom dependencies of every registered public endpoint, together with a
violation for any endpoint depending on a non-foundational axiom (in
particular `sorryAx`). -/
def axiomReport : CoreM (String × Array Finding) := do
  let env ← getEnv
  let mut out : Array Finding := #[]
  let mut s := "# Axiom report\n\nAxiom dependencies of every registered public endpoint.\n\n"
  s := s ++ "`#print axioms` cannot detect semantic vacuity: an endpoint quantified over an\n"
  s := s ++ "abstract semantic signature is axiom-clean and may still say nothing about\n"
  s := s ++ "Shimura varieties.  See Gate G1 in `SEMANTIC_GATE_SPECIFICATION.md`.\n\n"
  s := s ++ "| endpoint | axioms |\n| --- | --- |\n"
  for ep in publicEndpoints env do
    let axs ← Lean.collectAxioms ep
    s := s ++ s!"| `{ep}` | {axs.toList} |\n"
    for a in axs do
      if !permittedAxioms.contains a then
        out := out.push ⟨"G10", ep, .error, s!"depends on non-foundational axiom `{a}`"⟩
  return (s, out)

/-- Gate G10 as a finding-producing gate: the axiom dependencies of the public
endpoints, with an error for every non-foundational axiom. -/
def gateG10 : CoreM (Array Finding) := do
  let (_, fs) ← axiomReport
  return fs

/-! ## Running all gates -/

/-- The gate runner table: the single source of truth for *which gates exist*.
Each entry lists the gate identifiers the runner may emit, together with the
runner itself.  `runGatesOn` executes exactly this table and `implementedGateIds`
is derived from it; the published `gateCatalogue` must list exactly these
identifiers, in this order (kept in agreement by hand — the former
`RequestProject/Audit/GateTests.lean` self-consistency regression was retired
with the audit subsystem). -/
def gateRunners (ms : List Name) (allModules : List Name) :
    List (List String × MetaM (Array Finding)) :=
  [ (["G0"], liftM gateG0),
    (["G1", "G2"], gateG1G2),
    (["G3"], liftM (gateG3Modules ms)),
    (["G4"], gateG4),
    (["G5"], liftM (gateG5Modules ms)),
    (["G5a"], gateG5AuthoredModules allModules),
    (["G6", "G7"], liftM gateG6G7),
    (["G8"], liftM gateG8),
    (["G9"], liftM gateG9),
    (["G10"], liftM gateG10),
    (["G11"], gateG11) ]

/-- The gate identifiers the implementation can emit, derived from the runner
table rather than maintained by hand. -/
def implementedGateIds : List String :=
  (gateRunners [] []).flatMap (·.1)

/-- Run every environment-level gate over the given structure/value scan scope. -/
def runGatesOn (ms : List Name) : MetaM (Array Finding) := do
  let allModules := projectModules (← getEnv)
  let mut out : Array Finding := #[]
  for (_, runner) in gateRunners ms allModules do
    out := out ++ (← runner)
  return out

/-- Run every environment-level gate over the semantic core. -/
def runGates : MetaM (Array Finding) := runGatesOn coreModules

/-- The violations (error-severity findings) of a gate run. -/
def violations (fs : Array Finding) : Array Finding :=
  fs.filter (fun f => f.severity == .error)

/-- The catalogue of implemented gates: identifier, what it checks, and whether
the check is implemented at the `Environment`/`Expr` level or is still only
partially automated.  This is *gate implementation status*; it is deliberately
reported separately from the *current repository violation count*, since a gate
may be fully implemented and currently report no violations, or be implemented
and report many. -/
def gateCatalogue : List (String × String × String) :=
  [("G0", "every registered public endpoint exists and carries exactly one classification, \
and no blueprint endpoint's metadata claims it is proved",
     "implemented (Environment registry + docstrings)"),
   ("G1", "an endpoint quantified over an uninstantiated semantic signature, or with a \
registered trivial model, may not be classified above `blueprint`",
     "implemented (Environment + Expr of the statement)"),
   ("G2", "registered trivial-model certificates and intended instances exist, are \
propositions, and their elaborated values really invoke the endpoint they are registered for; \
`verified_endpoint` over a signature requires an intended instance",
     "implemented (Environment + Expr of the certificate's value)"),
   ("G3", "structures may not carry caller-selected semantics: no bare `Prop` field, no \
proposition/witness pair, no `Is…`/`Has…` predicate field, unless justified",
     "implemented (Environment structure fields; error unless justified)"),
   ("G4", "explicit arguments of a public endpoint must occur in its elaborated value; \
unused arguments registered `moonenv_load_bearing` are violations",
     "implemented (Meta, lambda telescope)"),
   ("G5", "no discarded computations / evidence-erasing binders",
     "implemented (Expr, syntactic; public endpoints and the semantic core)"),
   ("G5a", "no authored proof-typed binder is computed and then erased",
     "implemented (Expr + Meta, whole project; deduplicated authored-binder classes, \
a conservative proxy for source sites)"),
   ("G6", "a public endpoint proved by definitional equality must be whitelisted and \
classified as such",
     "implemented (Expr of the value + registry whitelist)"),
   ("G7", "a public endpoint whose proof is a projection must disclose that fact, with a \
permitted disclosure kind",
     "implemented (Expr of the value + registry disclosure)"),
   ("G8", "a registered scope restriction (`5 ≤ p`, named constants) must occur in the \
endpoint's statement",
     "implemented (Expr of the statement and of the definitions it mentions)"),
   ("G9", "every endpoint records its source location and transcription status",
     "implemented (Environment registry)"),
   ("G10", "axiom hygiene: no public endpoint may depend on a non-foundational axiom \
(reproducibility artefacts are additionally checked by the shell runner)",
     "implemented (Environment + shell)"),
   ("G11", "case branches and branch evidence must be load-bearing: no public endpoint may \
contain a case split whose motive has a uniform conclusion and whose branches all discard \
their branch-local evidence and end in the same term",
     "implemented (Expr, conservative sufficient criterion)")]

/-- Render the findings as a markdown report. -/
def markdownReport (fs : Array Finding) : String := Id.run do
  let errs := fs.filter (fun f => f.severity == .error)
  let warns := fs.filter (fun f => f.severity == .warning)
  let infos := fs.filter (fun f => f.severity == .info)
  let mut s := "# Semantic gate report\n\n"
  s := s ++ "This report is rendered from Lean's `Environment` and `Expr` trees (the former\n"
  s := s ++ "`RequestProject/Audit/GateReport.lean` driver was retired with the audit\n"
  s := s ++ "subsystem).  See `SEMANTIC_GATE_SPECIFICATION.md`.\n\n"
  s := s ++ "It reports two independent things, which must not be conflated:\n\n"
  s := s ++ "1. **gate implementation status** — which checks exist and how they are\n"
  s := s ++ "   implemented;\n"
  s := s ++ "2. **current repository violation count** — how many findings the implemented\n"
  s := s ++ "   checks currently raise against this repository.\n\n"
  s := s ++ "A gate being implemented says nothing about the repository being clean, and a\n"
  s := s ++ "violation count of zero says nothing about a gate being implemented.\n\n"
  s := s ++ "## 1. Gate implementation status\n\n"
  s := s ++ "| gate | checks | implementation | findings now (err/warn/info) |\n"
  s := s ++ "| --- | --- | --- | --- |\n"
  for (g, what, impl) in gateCatalogue do
    let e := (errs.filter (fun f => f.gate == g)).size
    let w := (warns.filter (fun f => f.gate == g)).size
    let i := (infos.filter (fun f => f.gate == g)).size
    s := s ++ s!"| {g} | {what} | {impl} | {e} / {w} / {i} |\n"
  s := s ++ "\nThe identifiers in this table are exactly the identifiers the implemented gate\n"
  s := s ++ "runners may emit (`Moonenv.implementedGateIds`, derived from the runner table\n"
  s := s ++ "`Moonenv.gateRunners`).  The catalogue is kept in agreement with the runner\n"
  s := s ++ "table by hand (the former `RequestProject/Audit/GateTests.lean`\n"
  s := s ++ "self-consistency regression was retired with the audit subsystem).\n"
  s := s ++ "\n## 2. Current repository violation count\n\n"
  s := s ++ s!"* violations (error): {errs.size}\n"
  s := s ++ s!"* warnings: {warns.size}\n"
  s := s ++ s!"* informational: {infos.size}\n\n"
  s := s ++ "The G5a findings are **deduplicated authored-binder classes**, a conservative\n"
  s := s ++ "proxy for the number of source sites, not an exact source-site count; see the\n"
  s := s ++ "docstring of `Moonenv.authoredDiscardedEvidence` and\n"
  s := s ++ "`SEMANTIC_GATE_SELF_AUDIT_1.md` for the residual over- and under-counting.\n"
  s := s ++ "A G5a finding whose declaration is registered `moonenv_discarded_ok` is\n"
  s := s ++ "downgraded to *informational* but never deleted: every registered reason is\n"
  s := s ++ "printed under `suppressed authored-discarded finding:` in the message below,\n"
  s := s ++ "so a suppression is always distinguishable from a disabled gate.\n\n"
  for (title, group) in [("Violations", errs), ("Warnings", warns), ("Informational", infos)] do
    s := s ++ s!"## {title}\n\n"
    if group.isEmpty then
      s := s ++ "None.\n\n"
    else
      s := s ++ "| gate | declaration | message |\n| --- | --- | --- |\n"
      for f in group do
        -- Multi-line messages (e.g. the payload of a `moonenv_discarded_ok`
        -- suppression) are rendered inside the table cell with explicit line
        -- breaks, so the reason really appears in the generated report.
        let msg := "<br>".intercalate (f.message.splitOn "\n")
        s := s ++ s!"| {f.gate} | `{f.decl}` | {msg} |\n"
      s := s ++ "\n"
  return s

/-! ## Source-type fidelity census (governance metadata)

Gate G3 asks whether a caller-selected semantic field is *disclosed*.  It does
not ask whether the Lean type of that field can denote the source object it is
named after.  The `moonenv_source_type_status` attribute records the second
question's answer, field group by field group, and the section below publishes
it in the generated report.  This is informational governance metadata, not
mathematics: a status is an editorial classification, and the underlying audit
is `GLOBAL_SOURCE_TYPE_CENSUS.md`. -/

/-- Every structure registered as a semantic signature, carrying a Gate G3
field justification, or already classified by the source-type census: the
population the census section must cover. -/
def registeredSemanticSignatures (env : Environment) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for e in entries env do
    if e.kind == "semantic_signature" || e.kind == "semantic_field_justification"
        || e.kind == "source_type_status" then
      unless out.contains e.decl do out := out.push e.decl
  return out

/-- The source-type fidelity section of the generated report: for every
registered semantic signature, its `moonenv_source_type_status` entries, or
`UNCLASSIFIED` if the census has not reached it yet. -/
def sourceTypeCensusSection (env : Environment) : String := Id.run do
  let mut s := "## Source-type fidelity of the registered semantic signatures\n\n"
  s := s ++ "This section is *governance metadata*, not a gate result.  Gate G3 records\n"
  s := s ++ "that a caller-selected field is disclosed; the statuses below record whether\n"
  s := s ++ "the Lean type of the corresponding source notion can denote the source object\n"
  s := s ++ "at all.  A G3 justification does **not** imply source-type fidelity.  The\n"
  s := s ++ "field-by-field audit is `GLOBAL_SOURCE_TYPE_CENSUS.md`; the permitted\n"
  s := s ++ "statuses are `Moonenv.sourceTypeStatuses`.\n\n"
  s := s ++ "| signature | status | reason |\n| --- | --- | --- |\n"
  for n in registeredSemanticSignatures env do
    let ps := payloads env "source_type_status" n
    if ps.isEmpty then
      s := s ++ s!"| `{n}` | UNCLASSIFIED | not yet reached by the source-type census |\n"
    else
      for p in ps do
        match p.splitOn " | " with
        | status :: rest =>
          let reason := " | ".intercalate rest
          s := s ++ s!"| `{n}` | {status} | {reason} |\n"
        | [] => s := s ++ s!"| `{n}` | (malformed payload) | {p} |\n"
  return s ++ "\n"

/-- Render the findings as JSON. -/
def jsonReport (fs : Array Finding) : String := Id.run do
  let mut s := "[\n"
  let mut first := true
  for f in fs do
    if first then first := false else s := s ++ ",\n"
    s := s ++ "  " ++ f.toJsonString
  return s ++ "\n]\n"

end Moonenv
