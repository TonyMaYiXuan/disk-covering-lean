module

public import DiskCovering.N25.Lower.B15.NonWheel.Source

@[expose] public section

/-! A short negative circuit can mix true extremal arcs of central
triangles with the original exterior shoulder bounds. The numeric cost
depends only on the typed directed steps of the circuit. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
open K9.Exterior.NineExterior K9.Exterior.NineExterior.WindowProgram K9.Exterior.NineExterior.WindowReplay K9.Exterior.NineExterior.WindowFrame
open scoped BigOperators

abbrev Triangle := K9.Core.NineCore.Face
inductive Leg where
  | shoulder (r : Row)
  | original (f : Triangle) (a b : Fin 15)
  deriving Inhabited

def Leg.edge : Leg → DiskCovering.Exact.Root.IntegerDifferenceBounds.Edge 15
  | .shoulder r=>r.edge
  | .original _ a b=>K9.Exterior.NineExterior.FaceProgram.edge (a,b)

def Leg.applicable (w : Word) : Leg → Bool
  | .shoulder r=>(K9.Exterior.NineExterior.NormalizedWindows.normalized w ∅ ∅).admits r
  | .original f a b=>
    let s := K9.Exterior.NineExterior.FaceProgram.anchors (K9.Exterior.NineExterior.NormalizedWindows.normalized w ∅ ∅) (K9.Core.NineCore.faceVertices f)
    decide (1<s.card) && K9.Exterior.NineExterior.FaceGap.certifiedEnd s a b

def Leg.presentIn (fs : Finset (Finset Nat)) : Leg → Bool
  | .shoulder _=>true
  | .original f _ _=>decide (K9.Core.NineCore.faceVertices f∈fs)

def Leg.present (core : Core) (r : Leg) : Bool := r.presentIn core.faces

structure Circuit where
  steps : Array Leg
  deriving Inhabited

def Circuit.closed (ds : Circuit) : Bool :=
  decide (0<ds.steps.size) && (List.finRange ds.steps.size).all (fun i=>
    decide (ds.steps[i].edge.target=ds.steps[finRotate ds.steps.size i].edge.source)) &&
    decide ((∑i : Fin ds.steps.size,ds.steps[i].edge.weight)<0)

inductive Obstruction where
  | empty (f : Triangle)
  | walk (d : Circuit)
  deriving Inhabited

def Obstruction.test (w : Word) : Obstruction → Bool
  | .empty f=>
    let s := K9.Exterior.NineExterior.FaceProgram.anchors (K9.Exterior.NineExterior.NormalizedWindows.normalized w ∅ ∅) (K9.Core.NineCore.faceVertices f)
    decide (1<s.card ∧ K9.Exterior.NineExterior.FaceGap.endpoints s=∅)
  | .walk d=>d.closed && d.steps.all (Leg.applicable w)

def Obstruction.presentIn (fs : Finset (Finset Nat)) : Obstruction → Bool
  | .empty f=>decide (K9.Core.NineCore.faceVertices f∈fs)
  | .walk d=>d.steps.all (Leg.presentIn fs)

def Obstruction.present (core : Core) (o : Obstruction) : Bool := o.presentIn core.faces

noncomputable section

theorem Leg.bound {w : Word} {t : Core} {x : Fin 15→ℝ} (physical : DiskCovering.N25.Lower.B15.NonWheel.FaceWindows.Feasible w t x)
    (r : Leg) (ok : r.applicable w=true) (present : r.present t=true) :
    x r.edge.target-x r.edge.source≤(r.edge.weight : ℝ) := by
  cases r with
  | shoulder row=>exact physical.word.bound row ok
  | original f a b=>
    obtain ⟨size,determined⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,v,these,cost⟩ := physical.shared _ (of_decide_eq_true present) (of_decide_eq_true size)
    have eqn : (u,v)=(a,b) := of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp determined _ these)
    cases eqn
    change x b-x a≤((ticks 3-seam a b : Int) : ℝ)
    rw [Int.cast_sub,seam_eq]
    dsimp only [gap] at cost
    linarith only [cost]

theorem excludes {w : Word} {t : Core} {x : Fin 15→ℝ} (physical : DiskCovering.N25.Lower.B15.NonWheel.FaceWindows.Feasible w t x)
    (o : Obstruction) (check : o.test w=true) (used : o.present t=true) : False := by
  cases o with
  | empty f=>
    obtain ⟨size,none⟩ := of_decide_eq_true check
    obtain ⟨a,b,positive,_⟩ := physical.shared _ (of_decide_eq_true used) size
    rw [none] at positive
    exact Finset.notMem_empty _ positive
  | walk d=>
    obtain ⟨whole,roles⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨both,price⟩ := Bool.and_eq_true_iff.mp whole
    obtain ⟨_,links⟩ := Bool.and_eq_true_iff.mp both
    let v (i : Fin d.steps.size) := x d.steps[i].edge.source
    have costs (i : Fin d.steps.size) : v (finRotate d.steps.size i)-v i≤(d.steps[i].edge.weight : ℝ) := by
      have b := Leg.bound physical d.steps[i]
        (Array.all_eq_true.mp roles i.val i.isLt)
        (Array.all_eq_true.mp used i.val i.isLt)
      have eqn := of_decide_eq_true (List.all_eq_true.mp links i (List.mem_finRange i))
      simpa only [v,eqn] using b
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>costs i)
    rw [Finset.sum_sub_distrib,Equiv.sum_comp,sub_self] at total
    have neg : (∑i : Fin d.steps.size,(d.steps[i].edge.weight : ℝ))<0 := by
      exact_mod_cast (of_decide_eq_true price : (∑i : Fin d.steps.size,d.steps[i].edge.weight)<0)
    linarith only [neg,total]

structure RowEntry where
  wordIndex : Fin 674
  rules : List Obstruction

def RowEntry.checked (e : RowEntry) : Bool :=
  e.rules.all (Obstruction.test (K9.Exterior.NineExterior.WheelAtlas.word e.wordIndex))

def RowEntry.blocks (e : RowEntry) (i : Fin 674) (t : Core) : Bool :=
  decide (e.wordIndex=i) && e.rules.any (Obstruction.present t)

theorem RowEntry.sound (e : RowEntry) {w : Word} {t : Core} {x : Fin 15→ℝ}
    (h : DiskCovering.N25.Lower.B15.NonWheel.FaceWindows.Feasible w t x) (i : Fin 674) (ident : w=K9.Exterior.NineExterior.WheelAtlas.word i)
    (ok : e.checked=true) (blocked : e.blocks i t=true) : False := by
  obtain ⟨k,hit⟩ := Bool.and_eq_true_iff.mp blocked
  have same : e.wordIndex=i := of_decide_eq_true k
  obtain ⟨o,inside,applies⟩ := List.any_eq_true.mp hit
  have tested := List.all_eq_true.mp ok o inside
  rw [same,←ident] at tested
  exact excludes h o tested applies

end
end DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
