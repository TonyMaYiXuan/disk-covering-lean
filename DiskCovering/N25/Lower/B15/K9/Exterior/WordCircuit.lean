module

public import DiskCovering.N25.Lower.B15.K9.Exterior.CanonicalWindows

@[expose] public section

/-! One directed negative circuit may be reused at any rotation or
reflection of the outer labels. Its cost is checked once in its own frame. -/

namespace DiskCovering.N25.B15.NineExterior.WordCircuit

open Classification CentralPatchBoundary WindowReplay WindowProgram WindowFrame SwitchPaths
open scoped BigOperators

inductive Kind | backwards | forward | common | linked deriving Inhabited, DecidableEq
structure Jump where
  a : Fin 15
  b : Fin 15
  kind : Kind
  deriving Inhabited, DecidableEq

def cost (j : Jump) : Int := match j.kind with
  | .backwards => seam j.b j.a
  | .forward => ticks 0-seam j.a j.b
  | .common => ticks 2-seam j.a j.b
  | .linked => ticks 3-seam j.a j.b

def nodes (j : Jump) (m : BoundaryPhase.CyclicMap 15) :
    Fin 15 × Fin 15 := (start m j.a j.b,stop m j.a j.b)

def attach (j : Jump) (m : BoundaryPhase.CyclicMap 15) (a b : Fin 9) : Row :=
  let p := nodes j m
  match j.kind with
  | .backwards => ⟨p.2,p.1,.monotone⟩
  | .forward => ⟨p.1,p.2,.rise⟩
  | .common => ⟨p.1,p.2,.same a⟩
  | .linked => ⟨p.1,p.2,.linked a b⟩

def valid (ds : Array Jump) : Bool :=
  decide (0<ds.size) && (List.finRange ds.size).all (fun i =>
    decide (ds[i].b=ds[finRotate ds.size i].a)) &&
      decide ((∑ i : Fin ds.size,cost ds[i])<0)

structure Realizes (w : Word) (x : Fin 15 → ℝ) : Prop where
  bound : ∀ r : Row,(NormalizedWindows.normalized w ∅ ∅).admits r=true →
    x r.edge.target-x r.edge.source≤(r.edge.weight : ℝ)

theorem moved (w : Word) (x : Fin 15 → ℝ) (h : Realizes w x)
    (j : Jump) (m : BoundaryPhase.CyclicMap 15) (a b : Fin 9)
    (ok : (NormalizedWindows.normalized w ∅ ∅).admits (attach j m a b)=true) :
    transport m x j.b-transport m x j.a≤(cost j : ℝ) := by
  have paid := h.bound _ ok
  have f := gap_transport m x j.a j.b
  have r := gap_transport m x j.b j.a
  have flip₁ : start m j.b j.a=stop m j.a j.b := by cases hr : m.reversed <;> simp [start,stop,hr]
  have flip₂ : stop m j.b j.a=start m j.a j.b := by cases hr : m.reversed <;> simp [start,stop,hr]
  rw [flip₁,flip₂] at r
  cases typ : j.kind <;>
    simp only [attach,nodes,typ,Row.edge,Row.cap,cost,Int.cast_sub,seam_eq] at paid ⊢ <;>
    dsimp only [gap] at f r <;> linarith only [paid,f,r]

def checkPlacement (ds : Array Jump) (w : Word) (m : BoundaryPhase.CyclicMap 15)
    (legs : Array (Fin 9 × Fin 9)) : Bool :=
  (List.finRange ds.size).all (fun i =>
    (NormalizedWindows.normalized w ∅ ∅).admits (attach ds[i] m legs[i.val]!.1 legs[i.val]!.2))

theorem impossible (ds : Array Jump) (source : valid ds=true) {w : Word} {x : Fin 15 → ℝ}
    (physical : Realizes w x) (m : BoundaryPhase.CyclicMap 15) (legs : Array (Fin 9 × Fin 9))
    (checked : checkPlacement ds w m legs=true) : False := by
  obtain ⟨both,cut⟩ := Bool.and_eq_true_iff.mp source
  obtain ⟨hn,chain⟩ := Bool.and_eq_true_iff.mp both
  have nz : 0<ds.size := of_decide_eq_true hn
  let xv (i : Fin ds.size) := transport m x ds[i].a
  have step (i : Fin ds.size) :
      xv (finRotate ds.size i)-xv i≤(cost ds[i] : ℝ) := by
    let p := legs[i.val]!
    have known := moved w x physical ds[i] m p.1 p.2
      (List.all_eq_true.mp checked i (List.mem_finRange i))
    have hh : ds[i].b=ds[finRotate ds.size i].a :=
      of_decide_eq_true (List.all_eq_true.mp chain i (List.mem_finRange i))
    simpa only [xv,hh] using known
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
  rw [Finset.sum_sub_distrib,Equiv.sum_comp,sub_self] at total
  have negative : (∑ i : Fin ds.size,(cost ds[i] : ℝ))<0 := by
    exact_mod_cast (of_decide_eq_true cut : (∑i : Fin ds.size,cost ds[i])<0)
  linarith

noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

theorem actual (two : TwoSteps C) (m : BoundaryPhase.CyclicMap 9) (rev : Bool)
    (short : ∀i,PhysicalWord.word (PhysicalWord.supporter C D P hB) rev i≤4) :
    let a := Relabel.supports C D P hB m
    let b := CanonicalWord.orientation m rev
    Realizes (PhysicalWord.word a b) (NormalizedWindows.angles C hB (PhysicalWord.order a b)) := by
  let a := Relabel.supports C D P hB m
  let b := CanonicalWord.orientation m rev
  let w := PhysicalWord.word a b
  have small (i : Fin 9) : w i≤4 := by
    rw [show w=CanonicalWord.atShell m (PhysicalWord.word (PhysicalWord.supporter C D P hB) rev) from
      CanonicalWord.physical_shift (PhysicalWord.supporter C D P hB) m rev]
    exact short _
  exact ⟨NormalizedWindows.normalized_bound C D P hB two w (PhysicalWord.order a b) ∅ ∅
    (CanonicalWindows.chart C D P hB m rev short) (PhysicalWord.seam a b) small⟩

end
end DiskCovering.N25.B15.NineExterior.WordCircuit
