module

public import DiskCovering.N29.Lower.B17.Valence.RefitFace

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Refit
open DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid Fan.B17Unit22.FanCentral Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.B17Unit22.TipChain

abbrev SignedEdge := (Nat × Nat) × Int
def reversed (e : SignedEdge) : SignedEdge := (e.1,-e.2)
def incidence (s : Payment) (w : Weights) : List SignedEdge :=
  [(undirected s.b s.c,w.a),(undirected s.c s.a,w.b),(undirected s.a s.b,w.c)]
noncomputable def amount (p : Nat→Point) (e : SignedEdge) := (e.2:ℝ)/100000*sqDist (p e.1.1) (p e.1.2)
private theorem distance (p : Nat→Point) (a b : Nat) : sqDist (p (undirected a b).1) (p (undirected a b).2)=sqDist (p a) (p b) := by
  rcases le_total a b with h|h
  · simp [undirected,min_eq_left h,max_eq_right h]
  · simp [undirected,min_eq_right h,max_eq_left h,sqDist];ring
theorem reflects (p : Nat→Point) (e : SignedEdge) : amount p (reversed e)= -amount p e := by
  simp only [amount,reversed,Int.cast_neg];ring
private theorem signed (p : Nat→Point) (ls : List SignedEdge) : ((ls.map reversed).map (amount p)).sum= -(ls.map (amount p)).sum := by
  induction ls with
  | nil=>simp
  | cons e es ih=>simp only [List.map_cons,List.sum_cons,reflects,ih];ring
private theorem «local» (p : Nat→Point) (s : Payment) (w : Weights) : ((incidence s w).map (amount p)).sum=charge p s w := by
  simp only [incidence,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,amount,distance,charge];ring
theorem cancellation (p : Nat→Point) (rows : List Payment) (w : Payment→Weights)
    (balanced : let es:=rows.flatMap fun s=>incidence s (w s);es.Perm (es.map reversed)) :
    (rows.map (fun s=>charge p s (w s))).sum=0 := by
  let all:=rows.flatMap fun s=>incidence s (w s)
  have zero:= (balanced.map (amount p)).sum_eq
  change (all.map (amount p)).sum=((all.map reversed).map (amount p)).sum at zero
  rw [signed] at zero
  have collect (ls : List Payment) :
      ((ls.flatMap (fun s=>incidence s (w s))).map (amount p)).sum=(ls.map (fun s=>charge p s (w s))).sum := by
    induction ls with
    | nil=>rfl
    | cons s ls ih=>simp only [List.flatMap_cons,List.map_append,List.sum_append,«local»,ih,List.map_cons,List.sum_cons]
  have z:= collect rows
  change (all.map (amount p)).sum=_ at z
  linarith only [zero,z]
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Refit
