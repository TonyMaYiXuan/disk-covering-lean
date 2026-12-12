module

public import DiskCovering.Exact.Interval.Interval
public import DiskCovering.Exact.Interval.ArithmeticDeriv
public import Lean.Elab.Command

@[expose] public section

/-!+An arithmetic DAG is stored once as topologically ordered instructions. These
commands elaborate it to transparent real functions and ordinary kernel-checked
interval and derivative proofs. The elaborator is not a trusted evaluator:
incorrect bounds, derivative targets, or input proofs must fail in Lean.

Keeping each node as a named function preserves sharing during elaboration and
lets mathematical bindings unfold only the original formula, rather than a
closed fold over the entire real-valued graph. Range and derivative batches can
live in separate modules without changing the graph or duplicating its rules.
-/

namespace DiskCovering.Exact.Interval.ArithmeticDAG

meta section
open Lean Elab Command Parser.Term

private inductive Node where
  | input (value : Term)
  | constant (value : Term)
  | add (a b : Nat)
  | neg (a : Nat)
  | mul (a b : Nat)
  | inv (a : Nat)
  | sqrt (a : Nat)
  deriving Inhabited

private initialize graphs : SimplePersistentEnvExtension (Name × Array Node)
    (NameMap (Array Node)) ← registerSimplePersistentEnvExtension {
  addImportedFn := mkStateFromImportedEntries (fun s p => s.insert p.1 p.2) {}
  addEntryFn := fun s p => s.insert p.1 p.2
}

declare_syntax_cat arithmeticNode
scoped syntax "input " term : arithmeticNode
scoped syntax "constant " term : arithmeticNode
scoped syntax "add " num num : arithmeticNode
scoped syntax "neg " num : arithmeticNode
scoped syntax "mul " num num : arithmeticNode
scoped syntax "inv " num : arithmeticNode
scoped syntax "sqrt " num : arithmeticNode

scoped syntax (name := dagDef) "arithmetic_dag " ident bracketedBinder
  " := " "[" arithmeticNode,* "]" : command
scoped syntax (name := dagRanges) "arithmetic_dag_ranges " ident ident ident
  bracketedBinder* " at " term " inputs " "[" term,* "]"
  " nodes " "[" num,* "]" : command

declare_syntax_cat arithmeticDirection
scoped syntax ident " => " term " at " term " inputs " "[" term,* "]" : arithmeticDirection
declare_syntax_cat arithmeticDerivative
scoped syntax "(" num "," num "," num ")" : arithmeticDerivative
scoped syntax (name := dagDerivatives) "arithmetic_dag_derivatives " ident ident ident ident
  bracketedBinder* " at " term " directions " "[" arithmeticDirection,* "]"
  " nodes " "[" arithmeticDerivative,* "]" : command

private def indexed (base : Ident) (i : Nat) : Ident :=
  mkIdent (base.getId.appendAfter (toString i))

private def derivative (base : Ident) (i k : Nat) : Ident :=
  mkIdent (base.getId.appendAfter s!"{i}_{k}")

private def lookup (base : Ident) : CommandElabM (Array Node) := do
  let state := graphs.getState (← getEnv)
  let id := base.getId
  let curNs ← getCurrNamespace
  let mut cands : Array Name := #[curNs ++ id]
  let mut p := curNs
  while !p.isAnonymous do
    p := p.getPrefix
    cands := cands.push (p ++ id)
  for od in ← getOpenDecls do
    if let .simple ns except := od then
      if !(id ∈ except) then
        cands := cands.push (ns ++ id)
  cands := cands.push id
  for name in cands do
    if let some graph := state.find? name then
      return graph
  throwErrorAt base "unknown arithmetic DAG {curNs ++ id}"

private def parseNode (s : TSyntax `arithmeticNode) : CommandElabM Node := do
  match s with
  | `(arithmeticNode| input $t) => pure (.input t)
  | `(arithmeticNode| constant $t) => pure (.constant t)
  | `(arithmeticNode| add $a:num $b:num) => pure (.add a.getNat b.getNat)
  | `(arithmeticNode| neg $a:num) => pure (.neg a.getNat)
  | `(arithmeticNode| mul $a:num $b:num) => pure (.mul a.getNat b.getNat)
  | `(arithmeticNode| inv $a:num) => pure (.inv a.getNat)
  | `(arithmeticNode| sqrt $a:num) => pure (.sqrt a.getNat)
  | _ => throwUnsupportedSyntax

private def references : Node → Array Nat
  | .input _ | .constant _ => #[]
  | .add a b | .mul a b => #[a,b]
  | .neg a | .inv a | .sqrt a => #[a]

@[command_elab dagDef, no_expose] def elabDag : CommandElab := fun stx => do
  let `(arithmetic_dag $base:ident $binder:bracketedBinder := [$instructions,*]) := stx
    | throwUnsupportedSyntax
  let `(bracketedBinder| ($p:ident : $_)) := binder | throwUnsupportedSyntax
  let graph ← instructions.getElems.mapM parseNode
  for h : i in [:graph.size] do
    let node := graph[i]
    for j in references node do
      unless j < i do throwErrorAt instructions.getElems[i]! "DAG node {i} refers forward to {j}"
    let ref := fun j => indexed base j
    let value ← match node with
      | .input t => pure t
      | .constant q => `((($q : ℚ) : ℝ))
      | .add a b => `($(ref a) $p + $(ref b) $p)
      | .neg a => `(-$(ref a) $p)
      | .mul a b => `(($(ref a) $p) * ($(ref b) $p))
      | .inv a => `(($(ref a) $p)⁻¹)
      | .sqrt a => `(Real.sqrt ($(ref a) $p))
    elabCommand (← `(command| noncomputable def $(ref i):ident $binder:bracketedBinder : ℝ := $value))
  let name := (← getCurrNamespace) ++ base.getId
  modifyEnv fun env => graphs.addEntry env (name, graph)

@[command_elab dagRanges, no_expose] def elabRanges : CommandElab := fun stx => do
  let `(arithmetic_dag_ranges $base:ident $ranges:ident $bounds:ident
      $binders:bracketedBinder* at $point inputs [$inputProofs,*] nodes [$indices:num,*]) := stx
    | throwUnsupportedSyntax
  let graph ← lookup base
  let mut inputIndex := 0
  let mut inputAt : Array Nat := #[]
  for node in graph do
    inputAt := inputAt.push inputIndex
    if let .input _ := node then inputIndex := inputIndex + 1
  unless inputProofs.getElems.isEmpty || inputProofs.getElems.size == inputIndex do
    throwError "expected {inputIndex} input range proofs"
  for index in indices.getElems do
    let i := index.getNat
    let some node := graph[i]? | throwErrorAt index "unknown DAG node {i}"
    let b := indexed bounds i
    let prior := fun j => indexed ranges j
    let bound := fun j => indexed bounds j
    let args ← binders.mapM fun binder => do
      let `(bracketedBinder| ($id:ident : $_)) := binder | throwUnsupportedSyntax
      pure (⟨id.raw⟩ : Term)
    let applied (j : Nat) : CommandElabM Term := do
      let id := prior j
      `( $id $args* )
    let proof ← match node with
      | .input _ => do
        let some proof := inputProofs.getElems[inputAt[i]!]? |
          throwErrorAt index "missing input range proof for DAG node {i}"
        pure proof
      | .constant q =>
        `(DiskCovering.Exact.Interval.subset (by decide +kernel : DiskCovering.Exact.Interval.CheckSubset ⟨$q,$q⟩ $b)
          (DiskCovering.Exact.Interval.constant $q))
      | .add a c => `(DiskCovering.Exact.Interval.add (by decide +kernel : DiskCovering.Exact.Interval.CheckAdd
          $(bound a) $(bound c) $b) $(← applied a) $(← applied c))
      | .neg a => `(DiskCovering.Exact.Interval.neg (by decide +kernel : DiskCovering.Exact.Interval.CheckNeg
          $(bound a) $b) $(← applied a))
      | .mul a c => `(DiskCovering.Exact.Interval.mul (by decide +kernel : DiskCovering.Exact.Interval.CheckMul
          $(bound a) $(bound c) $b) $(← applied a) $(← applied c))
      | .inv a => `(DiskCovering.Exact.Interval.inv (by decide +kernel : DiskCovering.Exact.Interval.CheckInv
          $(bound a) $b) $(← applied a))
      | .sqrt a => `(DiskCovering.Exact.Interval.sqrt (by decide +kernel : DiskCovering.Exact.Interval.CheckSqrt
          $(bound a) $b) $(← applied a))
    elabCommand (← `(command| theorem $(prior i):ident $binders:bracketedBinder* :
      DiskCovering.Exact.Interval.Contains $b ($(indexed base i) $point) := $proof))

@[command_elab dagDerivatives, no_expose] def elabDerivatives : CommandElab := fun stx => do
  let `(arithmetic_dag_derivatives $base:ident $derivs:ident $ranges:ident $bounds:ident
      $binders:bracketedBinder* at $point directions [$directionsStx,*] nodes [$entries,*]) := stx
    | throwUnsupportedSyntax
  let graph ← lookup base
  let args ← binders.mapM fun binder => do
    let `(bracketedBinder| ($id:ident : $_)) := binder | throwUnsupportedSyntax
    pure (⟨id.raw⟩ : Term)
  for entry in entries.getElems do
    let `(arithmeticDerivative| ($ni:num, $ki:num, $oi:num)) := entry
      | throwUnsupportedSyntax
    let i := ni.getNat; let k := ki.getNat; let out := oi.getNat
    let some node := graph[i]? | throwErrorAt ni "unknown DAG node {i}"
    let some direction := directionsStx.getElems[k]? | throwErrorAt ki "unknown derivative direction {k}"
    let `(arithmeticDirection| $u:ident => $along at $x inputs [$inputProofs,*]) := direction
      | throwUnsupportedSyntax
    let fn := indexed base i
    let target := indexed base out
    let applied (j : Nat) : CommandElabM Term := do
      let id := derivative derivs j k
      `($id $args*)
    let proof ← match node with
      | .input _ => do
        let inputIndex := (graph.toList.take i).countP fun n => match n with
          | .input _ => true | _ => false
        let some inputProof := inputProofs.getElems[inputIndex]? | throwError "missing input derivative"
        `(by simpa only [$fn:term, $target:term, Rat.cast_one, Rat.cast_zero] using $inputProof)
      | .constant q => `(by simpa only [$fn:term, $target:term, Rat.cast_zero] using hasDerivAt_const $x (($q : ℚ) : ℝ))
      | .add a b => `(($(← applied a)).add $(← applied b))
      | .neg a => `(($(← applied a)).neg)
      | .mul a b => `(($(← applied a)).mul $(← applied b))
      | .inv a | .sqrt a => do
        let range := indexed ranges a
        let b := indexed bounds a
        let nonzero ← `(DiskCovering.Exact.Interval.ne_zero
          (by decide +kernel : 0 < DiskCovering.Exact.Interval.Bounds.lo $b ∨ DiskCovering.Exact.Interval.Bounds.hi $b < 0) ($range $args*))
        match node with
        | .inv _ => `(deriv_inv_form $(← applied a) $nonzero)
        | _ => `(deriv_sqrt_form $(← applied a) $nonzero)
    elabCommand (← `(command| theorem $(derivative derivs i k):ident $binders:bracketedBinder* : HasDerivAt (fun $u => $fn $along) ($target $point) $x := $proof))

end
end DiskCovering.Exact.Interval.ArithmeticDAG
