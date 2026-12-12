module

public import DiskCovering.N23.Root.CoordinateInput

@[expose] public section

namespace DiskCovering.N23.Root
open Exact.Interval (deriv_inv_form deriv_sqrt_form)

meta section
open Lean Elab Command

declare_syntax_cat n23DerivativeEntry
scoped syntax "(" num "," num "," num ")" : n23DerivativeEntry
scoped syntax (name := n23DerivativeBatch)
  "n23_derivatives " "[" n23DerivativeEntry,* "]" : command

/-- The DAG nodes live in the current namespace or in an opened one. -/
private def resolveNode (ns : Name) (i : Nat) : CommandElabM Name := do
  let nm := Name.mkSimple s!"node{i}"
  let env ← getEnv
  if env.contains (ns ++ nm) then
    return ns ++ nm
  for d in (← getOpenDecls) do
    if let .simple opened _ := d then
      if env.contains (opened ++ nm) then
        return opened ++ nm
  throwError "DAG node {nm} not found from namespace {ns}"

/-- Derivative theorems are declared in the current namespace, next to their block. -/
private def derivativeName (node : Name) (k : Nat) : Ident :=
  mkIdent (Name.mkSimple s!"derivative{node.getString!.drop 4}_{k}")

private def resolveRangeIdent (node : Name) (part : String) : CommandElabM Ident := do
  let nm := Name.mkSimple (part ++ (node.getString!.drop 4).toString)
  let env ← getEnv
  let sameNs := node.getPrefix ++ nm
  if env.contains sameNs then
    return mkIdent sameNs
  for d in (← getOpenDecls) do
    if let .simple ns _ := d then
      let cand := ns ++ nm
      if env.contains cand then
        return mkIdent cand
  return mkIdent nm

private def operation (node : Name) : CommandElabM Expr := do
  let .lam _ _ body _ := (← getConstInfoDefn node).value
    | throwError "Expected a node function at {node}"
  pure body

private def operand (node : Name) (body : Expr) (fromEnd : Nat) : CommandElabM Name := do
  let args := body.getAppArgs
  let some expr := args[args.size - fromEnd]? | throwError "Missing operand in {node}"
  let .const name _ := expr.getAppFn | throwError "Expected a named operand in {node}"
  unless name.getPrefix == node.getPrefix && name.getString!.startsWith "node" do
    throwError "Expected a DAG node operand in {node}, got {name}"
  pure name

/-- Elaborate the original derivative triples to kernel-checked proofs.
Rewrite each coordinate update at its base point before comparing the
derivative expression, so the arithmetic DAG keeps its shared nodes. -/
@[command_elab n23DerivativeBatch, no_expose]
def elabDerivativeBatch : CommandElab := fun stx => withEnableInfoTree false do
  let `(n23_derivatives [$entries,*]) := stx | throwUnsupportedSyntax
  let ns ← getCurrNamespace
  for entry in entries.getElems do
    let `(n23DerivativeEntry| ($ni:num, $ki:num, $oi:num)) := entry | throwUnsupportedSyntax
    let node ← resolveNode ns ni.getNat
    let out ← resolveNode ns oi.getNat
    let k := ki.getNat
    let coord : Term := ⟨ki.raw⟩
    let theoremName := mkIdent (Name.mkSimple (derivativeName node k).getId.getString!)
    let nodeId := mkIdent node
    let outId := mkIdent out
    let vector := mkIdent `Vector
    let rootBox := mkIdent `RootBox
    let z := mkIdent `z
    let hz := mkIdent `hz
    let body ← operation node
    let .const rule _ := body.getAppFn | throwError "Unsupported operation in {node}"
    let target ← operation out
    let operands := operand node body
    let mut unfolded := #[outId, nodeId]
    let tacticBody ← if rule == `HAdd.hAdd || rule == `HMul.hMul then do
      let a := derivativeName (← operands 2) k
      let b := derivativeName (← operands 1) k
      if rule == `HAdd.hAdd then
        `(tactic| exact ($a $z $hz).add ($b $z $hz))
      else
        unfolded := unfolded.push (mkIdent (← operand out target 2))
        unfolded := unfolded.push (mkIdent (← operand out target 1))
        `(tactic| simpa only [Function.update_eq_self] using! ($a $z $hz).mul ($b $z $hz))
    else if rule == `Neg.neg then do
      let a := derivativeName (← operands 1) k
      `(tactic| exact ($a $z $hz).neg)
    else if rule == `Inv.inv || rule == `Real.sqrt then do
      let a ← operands 1
      let aId := mkIdent a
      let d := derivativeName a k
      let bound ← resolveRangeIdent a "bound"
      let range ← resolveRangeIdent a "range"
      let nonzero ← `(term| (show $aId (Function.update $z $coord ($z $coord)) ≠ 0 by
        rw [Function.update_eq_self]
        exact Exact.Interval.ne_zero (by decide +kernel : 0 < Exact.Interval.Bounds.lo $bound ∨
          Exact.Interval.Bounds.hi $bound < 0) ($range $z $hz)))
      if rule == `Inv.inv then
        let prod ← operand out target 1
        let factor ← operand prod (← operation prod) 2
        unfolded := unfolded.push (mkIdent prod) |>.push (mkIdent factor)
        `(tactic| simpa only [Function.update_eq_self] using! Exact.Interval.deriv_inv_form ($d $z $hz) $nonzero)
      else
        let inv ← operand out target 1
        let prod ← operand inv (← operation inv) 1
        let two ← operand prod (← operation prod) 2
        unfolded := unfolded.push (mkIdent inv) |>.push (mkIdent prod) |>.push (mkIdent two)
        `(tactic| simpa only [Function.update_eq_self, Rat.cast_ofNat] using!
          Exact.Interval.deriv_sqrt_form ($d $z $hz) $nonzero)
    else if rule == `Rat.cast then
      `(tactic| simpa only [Rat.cast_zero] using! hasDerivAt_const ($z $coord) ($nodeId $z))
    else
      throwError "Unsupported derivative operation {rule} in {node}"
    let hname := if rule == `Rat.cast then mkIdent `_hz else hz
    elabCommand (← `(command| theorem $theoremName ($z : $vector) ($hname : $z ∈ $rootBox) :
        HasDerivAt (fun t => $nodeId (Function.update $z $coord t)) ($outId $z) ($z $coord) := by
      delta $unfolded*; $tacticBody:tactic))

end

end DiskCovering.N23.Root
