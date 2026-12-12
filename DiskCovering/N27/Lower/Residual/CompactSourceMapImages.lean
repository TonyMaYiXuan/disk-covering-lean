module

public import DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary

@[expose] public section

/-! Common physical-face image recipe. For each original face, retain its
positive/full required centers in original arm order and repeat the first
required center only to complete the existing triple representation. The
original source-map checker still proves that this one common face witness
realizes all required arms. No face or center is selected afresh per rod. -/
namespace DiskCovering.N27.Lower.Residual.CompactSourceMapImages
open DiskCovering.Geometry.Basic (length)

def label (n : Nat) : Fin 27 := ⟨n%27,Nat.mod_lt _ (by decide)⟩

def images (d : Data) (centers : List Nat) : List (Fin 3 → Fin 27) :=
  (d.geometry.faces.zipIdx).map fun fi =>
    let offset := ((d.geometry.faces.take fi.2).map List.length).sum
    let active := fi.1.zipIdx.filter fun v =>
      !d.positiveScope || decide (0 < d.weights.getD (offset+v.2) 0)
    let used := active.map fun v => centers.getD v.1 0
    fun j => label (used.getD j.val (used.getD 0 0))

def requiredVertices (d : Data) (f : Nat) : List Nat :=
  ((d.geometry.rods.zipIdx).filter (fun re =>
    decide (re.1.1=Hub.face f) && (!d.positiveScope || decide (0<d.weights.getD re.2 0)))).map
      (fun re => re.1.2)

/-- The required cliques use the same global center map as every face image.
Singletons retain their original self-pair; no new geometric witness is inferred. -/
def requiredPairs (d : Data) (center : Fin 27 → Fin 27) : List (Fin 27 × Fin 27) :=
  ((((List.range d.geometry.faces.length).flatMap fun f =>
    let vertices := ((requiredVertices d f).map (fun v => center (label v))).toFinset.sort (· ≤ ·)
    match vertices with
    | [a] => [(a,a)]
    | _ => vertices.flatMap (fun a => vertices.filterMap
        (fun b => if a < b then some (a,b) else none))).map toLex).toFinset.sort (· ≤ ·)).map ofLex

end DiskCovering.N27.Lower.Residual.CompactSourceMapImages
