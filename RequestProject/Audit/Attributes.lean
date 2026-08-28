import Lean

/-!
# Audit attributes and registry for the Vasiu–Moonen repository

This module implements the declaration registry required by
`SEMANTIC_GATE_SPECIFICATION.md` (Gate G0 and its dependents).  It defines a
single persistent environment extension holding *audit entries*, together with
the attributes that write into it.

Every attribute may be attached either at the declaration site
(`@[moonenv_blueprint_endpoint] theorem ...`) or, for declarations living in
other modules, retroactively with

```lean
attribute [moonenv_public_endpoint] SomeNamespace.someTheorem
```

The latter is what `RequestProject/Audit/Registry.lean` uses, so that the
mathematical modules themselves need not be edited while the public surface is
frozen.

The registry is deliberately *data*, not prose: the gate implementation in
`RequestProject/Audit/EnvironmentGates.lean` consumes only these entries and
Lean's `Environment`/`Expr` trees.
-/

open Lean

namespace Moonenv

/-- One audit registry entry: a declaration, the kind of audit fact recorded
about it, and an optional string payload (justification, target endpoint name,
argument list, adapter kind, …). -/
structure Entry where
  /-- The declaration the entry is about. -/
  decl : Name
  /-- The kind of registry fact, e.g. `"public_endpoint"`. -/
  kind : String
  /-- Auxiliary payload; empty for the pure tag attributes. -/
  arg : String := ""
  deriving Inhabited, Repr, BEq

/-- The persistent environment extension holding all audit entries. -/
initialize moonenvExt : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ess => ess.foldl (init := #[]) (· ++ ·)
  }

/-- All audit entries visible in the environment `env`. -/
def entries (env : Environment) : Array Entry :=
  moonenvExt.getState env

/-- All audit entries of a given kind. -/
def entriesOfKind (env : Environment) (kind : String) : Array Entry :=
  (entries env).filter (fun e => e.kind == kind)

/-- Payloads of all entries of a given kind attached to `decl`. -/
def payloads (env : Environment) (kind : String) (decl : Name) : Array String :=
  ((entries env).filter (fun e => e.kind == kind && e.decl == decl)).map (·.arg)

/-- Is `decl` tagged with an entry of the given kind? -/
def hasKind (env : Environment) (kind : String) (decl : Name) : Bool :=
  (entries env).any (fun e => e.kind == kind && e.decl == decl)

/-- Record an entry in the current environment. -/
def record (decl : Name) (kind : String) (arg : String := "") : CoreM Unit :=
  modifyEnv fun env => moonenvExt.addEntry env { decl := decl, kind := kind, arg := arg }

/-- Extract a string literal from attribute syntax. -/
private def getStr (stx : Syntax) : CoreM String := do
  match stx.isStrLit? with
  | some s => return s
  | none => throwError "expected a string literal, got{indentD stx}"

/-- The permitted source-type fidelity statuses of the global source-type
census (`GLOBAL_SOURCE_TYPE_CENSUS.md`).  These classify a *type*, not a proof:
they say whether the Lean type of a semantic field can denote the source object
it is named after.

* `TYPE_EXACT` — the Lean type can denote the actual source object/property
  without redesign;
* `TYPE_FAITHFUL_BLUEPRINT` — the mathematics is external, but every object the
  property depends on is present with the right kind of structure;
* `STRUCTURALLY_REAL_BUT_WRONG_BASE` — the object is an actual mathematical
  object of the right kind (ring, algebra, Hopf algebra, affine group, closed
  subgroup), but it lives over a base ring/scheme the source does not use for
  it, so its type still cannot denote the source object;
* `SOURCE_INDEXED_BUT_UNDER_TYPED` — the right names/letters occur, but their
  types are too weak (e.g. abstract group points instead of an algebraic group);
* `DETACHED_SEMANTIC_PREDICATE` — the caller chooses a predicate whose arguments
  do not determine the source property;
* `BARE_PROP_PLACEHOLDER` — a proposition together with its own witness instead
  of a typed source statement;
* `CONCLUSION_EQUIVALENT_INTERFACE` — the source package directly contains the
  result the endpoint claims to derive. -/
def sourceTypeStatuses : List String :=
  ["TYPE_EXACT", "TYPE_FAITHFUL_BLUEPRINT", "STRUCTURALLY_REAL_BUT_WRONG_BASE",
   "SOURCE_INDEXED_BUT_UNDER_TYPED",
   "DETACHED_SEMANTIC_PREDICATE", "BARE_PROP_PLACEHOLDER",
   "CONCLUSION_EQUIVALENT_INTERFACE"]

/-! ## Tag attributes (no payload) -/

syntax (name := moonenv_public_endpoint) "moonenv_public_endpoint" : attr
syntax (name := moonenv_blueprint_endpoint) "moonenv_blueprint_endpoint" : attr
syntax (name := moonenv_verified_endpoint) "moonenv_verified_endpoint" : attr
syntax (name := moonenv_external_interface) "moonenv_external_interface" : attr
syntax (name := moonenv_toy_instance) "moonenv_toy_instance" : attr
syntax (name := moonenv_semantic_signature) "moonenv_semantic_signature" : attr

/-! ## Attributes with payloads -/

syntax (name := moonenv_load_bearing) "moonenv_load_bearing" (ident)+ : attr
syntax (name := moonenv_projection_adapter) "moonenv_projection_adapter" str : attr
syntax (name := moonenv_rfl_whitelist) "moonenv_rfl_whitelist" str : attr
syntax (name := moonenv_semantic_field_justification)
  "moonenv_semantic_field_justification" str : attr
syntax (name := moonenv_intended_instance) "moonenv_intended_instance" ident : attr
syntax (name := moonenv_trivial_model) "moonenv_trivial_model" ident : attr
syntax (name := moonenv_discarded_ok) "moonenv_discarded_ok" str : attr
syntax (name := moonenv_scope_const) "moonenv_scope_const" ident : attr
syntax (name := moonenv_scope_five_le_p) "moonenv_scope_five_le_p" : attr
syntax (name := moonenv_source_record) "moonenv_source_record" str str str : attr
syntax (name := moonenv_source_type_status)
  "moonenv_source_type_status" ident str : attr

initialize registerBuiltinAttribute {
  name := `moonenv_public_endpoint
  descr := "Marks a declaration as a public, Moonen-facing endpoint of this repository."
  applicationTime := .afterTypeChecking
  add := fun decl _stx _kind => record decl "public_endpoint" }

initialize registerBuiltinAttribute {
  name := `moonenv_blueprint_endpoint
  descr := "Classification: blueprint — a specification of proof obligations, not verified mathematics."
  applicationTime := .afterTypeChecking
  add := fun decl _stx _kind => record decl "blueprint_endpoint" }

initialize registerBuiltinAttribute {
  name := `moonenv_verified_endpoint
  descr := "Classification: verified mathematics about concrete objects."
  applicationTime := .afterTypeChecking
  add := fun decl _stx _kind => record decl "verified_endpoint" }

initialize registerBuiltinAttribute {
  name := `moonenv_external_interface
  descr := "Classification: an exact interface to an external (unformalized) source theorem."
  applicationTime := .afterTypeChecking
  add := fun decl _stx _kind => record decl "external_interface" }

initialize registerBuiltinAttribute {
  name := `moonenv_toy_instance
  descr := "Classification: a toy model. NOT a Shimura-theoretic instantiation."
  applicationTime := .afterTypeChecking
  add := fun decl _stx _kind => record decl "toy_instance" }

initialize registerBuiltinAttribute {
  name := `moonenv_semantic_signature
  descr := "Marks a structure as an abstract semantic signature (caller-selected meanings)."
  applicationTime := .afterTypeChecking
  add := fun decl _stx _kind => record decl "semantic_signature" }

initialize registerBuiltinAttribute {
  name := `moonenv_load_bearing
  descr := "Declares the named arguments of a theorem to be load-bearing; the gate fails if they are unused."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    let mut names : Array String := #[]
    for a in stx.getArgs do
      if a.isIdent then names := names.push a.getId.toString
      else for b in a.getArgs do
        if b.isIdent then names := names.push b.getId.toString
    if names.isEmpty then
      throwError "moonenv_load_bearing expects at least one argument name"
    for n in names do record decl "load_bearing" n }

initialize registerBuiltinAttribute {
  name := `moonenv_projection_adapter
  descr := "Discloses that a declaration's proof is a projection; payload is one of adapter/interface projection/packaging theorem/mathematical theorem."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    let s ← getStr (stx.getArg 1)
    record decl "projection_adapter" s }

initialize registerBuiltinAttribute {
  name := `moonenv_rfl_whitelist
  descr := "Whitelists a declaration expected to close by definitional equality; payload is the reason."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    let s ← getStr (stx.getArg 1)
    record decl "rfl_whitelist" s }

initialize registerBuiltinAttribute {
  name := `moonenv_semantic_field_justification
  descr := "Justifies the semantic proposition fields of a structure; payload is the justification."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    let s ← getStr (stx.getArg 1)
    record decl "semantic_field_justification" s }

initialize registerBuiltinAttribute {
  name := `moonenv_intended_instance
  descr := "Registers this declaration as an intended concrete instantiation of the named endpoint."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    let i := stx.getArg 1
    unless i.isIdent do throwError "moonenv_intended_instance expects an endpoint name"
    let n ← realizeGlobalConstNoOverload i
    record decl "intended_instance" n.toString }

initialize registerBuiltinAttribute {
  name := `moonenv_trivial_model
  descr := "Registers this declaration as a trivial-model (PUnit/True) certificate for the named endpoint."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    let i := stx.getArg 1
    unless i.isIdent do throwError "moonenv_trivial_model expects an endpoint name"
    let n ← realizeGlobalConstNoOverload i
    record decl "trivial_model" n.toString }

initialize registerBuiltinAttribute {
  name := `moonenv_discarded_ok
  descr := "Audit-only suppression of the discarded-computation gate; payload is the mandatory reason."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    let s ← getStr (stx.getArg 1)
    record decl "discarded_ok" s }

initialize registerBuiltinAttribute {
  name := `moonenv_scope_const
  descr := "Requires the named constant to occur in the endpoint's statement (scope-in-types gate)."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    let i := stx.getArg 1
    unless i.isIdent do throwError "moonenv_scope_const expects a constant name"
    let n ← realizeGlobalConstNoOverload i
    record decl "scope_const" n.toString }

initialize registerBuiltinAttribute {
  name := `moonenv_scope_five_le_p
  descr := "Requires the restriction `5 ≤ p` to occur in the endpoint's statement (scope-in-types gate)."
  applicationTime := .afterTypeChecking
  add := fun decl _stx _kind => record decl "scope_five_le_p" }

initialize registerBuiltinAttribute {
  name := `moonenv_source_type_status
  descr := "Source-type fidelity status of a registered semantic signature (governance metadata, not mathematics); payload is one of the statuses of `Moonenv.sourceTypeStatuses` together with a reason."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    let i := stx.getArg 1
    unless i.isIdent do
      throwError "moonenv_source_type_status expects a status identifier"
    let status := i.getId.toString
    unless sourceTypeStatuses.contains status do
      throwError "unknown source-type status `{status}`; permitted statuses are \
        {sourceTypeStatuses}"
    let reason ← getStr (stx.getArg 2)
    record decl "source_type_status" s!"{status} | {reason}" }

initialize registerBuiltinAttribute {
  name := `moonenv_source_record
  descr := "Source record: document identifier, section/theorem number, transcription status."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    let doc ← getStr (stx.getArg 1)
    let sec ← getStr (stx.getArg 2)
    let fid ← getStr (stx.getArg 3)
    record decl "source_record" s!"{doc} | {sec} | {fid}" }

/-- The four mutually exclusive classifications of Gate G0. -/
def classificationKinds : List String :=
  ["blueprint_endpoint", "verified_endpoint", "external_interface", "toy_instance"]

/-- The permitted transcription statuses of Gate G9. -/
def fidelityStatuses : List String :=
  ["verbatim", "checked paraphrase", "primary text unavailable"]

/-- Whether Moonen's §5 primary text is present in this repository.  While this
is `false`, Gate G9 refuses the `verbatim` transcription status. -/
def moonenPrimaryTextAvailable : Bool := false

end Moonenv
