module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec

@[expose] public section

/-! Cheap face and graph data derived from one source and one center map.
The original full/positive arm predicate is retained.  The consumers run
the complete SourceGraphTransport check on the resulting recipes; there
is no assumption that a truncated or degenerate face is geometrically valid.
This pure representation is shared by B16 support maps and phase maps. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

def parseCenters : DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.Parser (Array (Fin 27)) := do
  pure (← DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.fixedList 27 (DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.fin 27)).toArray

def faceLabels (d : Data) (center : Nat → Fin 27) (f : Nat) : List (Fin 27) :=
  let offset := ((d.geometry.faces.take f).map List.length).sum
  let face := d.geometry.faces.getD f []
  let active := face.zipIdx.filter fun vi =>
    !d.positiveScope || decide (0 < d.weights.getD (offset + vi.2) 0)
  ((active.map fun vi => center vi.1).toFinset.sort (· ≤ ·))

def recipe (labels : List (Fin 27)) : Recipe 27 :=
  match labels with
  | [] => .point 0
  | [a] => .point a
  | [a,b] => .pair a b
  | a :: b :: c :: _ => .face a b c

def recipes (d : Data) (center : Nat → Fin 27) : List (Recipe 27) :=
  (List.range d.geometry.faces.length).map fun f => recipe (faceLabels d center f)

def edgeMask (a b : Fin 27) : Nat :=
  if a=b then 0 else 2^(27*min a.val b.val+max a.val b.val)

def recipeMask : Recipe 27 → Nat
  | .point _ => 0
  | .pair a b => edgeMask a b
  | .face a b c => edgeMask a b ||| edgeMask b c ||| edgeMask c a

def recipesMask (rs : List (Recipe 27)) : Nat :=
  rs.foldl (fun mask r => mask ||| recipeMask r) 0

end DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes
