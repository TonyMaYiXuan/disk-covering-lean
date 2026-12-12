module

public import DiskCovering.N30.Lower.B18.Planar.Phases.Tree
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseBounds Classification.UnifiedKernels.SparseStars Four.B18Actual.FourCircle DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

structure Path where
  u : Nat
  v : Nat
  length : Nat
  weight : Nat
  deriving Inhabited

def read (s : String) : Path := match DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseTree.natural s with
  | [u,v,d,w]=>⟨u,v,d,w⟩
  | _=>default

def readPathCS : Exact.Certificate.CompactStream.Reader Path := fun c => do
  let (u, c) ← Exact.Certificate.CompactStream.readNat c
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  let (d, c) ← Exact.Certificate.CompactStream.readNat c
  let (w, c) ← Exact.Certificate.CompactStream.readNat c
  return (⟨u, v, d, w⟩, c)

def decodePathsCS (p : Exact.Certificate.CompactStream.Payload) : List Path :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readPathCS)).getD []

def normalized (ps : List Path) :=
  let budget:=(ps.map (fun p=>p.weight*p.length^2)).sum
  ps.map (fun p=>{p with weight:=p.weight*DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.unit/budget})

def wires (ps : List Path) : List Edge := ps.map (fun p=>(p.u,p.v,p.weight))
def charge (ps : List Path) := (ps.map (fun p=>p.weight*p.length^2)).sum

def step (fs : List (List Nat)) (a : Nat) (g : Lenses.B18Actual.LensWindows.Adjacency) : Nat→Finset Nat
  | 0=>{a}
  | k+1=>Lenses.B18Actual.LensWindows.grow fs g (step fs a g k)

theorem step_eq (fs : List (List Nat)) (a k : Nat) :
    step fs a (Lenses.B18Actual.LensWindows.prepare fs) k=K8.B18Actual.EightPath.reaches fs a k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [step,ih]
    simp only [Lenses.B18Actual.LensWindows.grow,funext (Lenses.B18Actual.LensWindows.cached_eq fs),K8.B18Actual.EightPath.reaches]; rfl

def realPaths (fs : List (List Nat)) (ps : List Path) :=
  let adj:=Lenses.B18Actual.LensWindows.prepare fs
  ps.all (fun p=>decide (p.v∈step fs p.u adj p.length))

def windowsOK (fs : List (List Nat)) (box : List Window) :=
  let bounds:=Lenses.B18Actual.LensWindows.closed fs
  box.all (fun s=>decide (s.lo≤lower bounds s.arc ∧ upper bounds s.arc≤s.hi))

def initial : Matrix→List Window→Matrix
  | M,[]=>M
  | M,w::ws=>initial (add M w) ws

structure Network where
  paths : List Path
  box : List Window
  tree : DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseTree.Tree
  deriving Inhabited

def paid (pool : Array DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseLines.Line) (n : Network) :=
  let ps:=normalized n.paths
  let tbl:=DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.conductTable (wires ps)
  decide (charge ps≤DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.unit) && DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseTree.check pool (fun a => tbl.getD a.val 0) n.tree
    (initial start n.box) n.box.toArray

def attaches (fs : List (List Nat)) (n : Network) :=
  realPaths fs n.paths && windowsOK fs n.box

noncomputable section

private theorem budget {r : ℝ} {fs : List (List Nat)} (F : Lenses.B18Actual.LensWindows.Frame r fs) (rr : 0≤r)
    (upper : r≤upperRadius) (ps : List Path) (paths : ∀p∈ps,p.v∈K8.B18Actual.EightPath.reaches fs p.u p.length) :
    cost F.measure.point (wires ps)≤(charge ps:ℝ)*upperRadius^2 := by
  induction ps with
  | nil=>simp [cost,wires,charge]
  | cons p ps ih=>
    have reach:=K8.B18Actual.EightPath.distance F.measure rr p.u p.length p.v (paths p (by simp))
    have radius:=mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg p.length)
    have bound:=pow_le_pow_left₀ (length_nonneg _) (reach.trans radius) 2
    rw [length_sq,mul_pow] at bound
    change sqDist (F.measure.point p.u) (F.measure.point p.v)≤(p.length:ℝ)^2*upperRadius^2 at bound
    have row:=mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg p.weight)
    have tail:=ih (fun q m=>paths q (List.mem_cons_of_mem _ m))
    simp only [wires,List.map_cons,cost,charge,List.sum_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at tail ⊢
    linarith only [row,tail]

private theorem initialized (x : Fin 18→ℝ) (M : Matrix) (box : List Window) (base : valid x M)
    (real : ∀w∈box,holds x w) : valid x (initial M box) := by
  induction box generalizing M with
  | nil=>exact base
  | cons w ws ih=>
      rw [initial]
      exact ih (add M w) (add_sound x M base w (real w (by simp)))
        (fun s m=>real s (List.mem_cons_of_mem _ m))

theorem excluded {n : Nat} {V : RadialStrictVoronoiCover n radius} {fs : List (List Nat)}
    (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (pool : Array DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseLines.Line)
    (known : ∀i : Fin pool.size,DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseTree.Supported pool[i]) (net : Network)
    (money : paid pool net=true) (bond : attaches fs net=true) : False := by
  obtain ⟨fees,tree⟩:=Bool.and_eq_true_iff.mp money
  obtain ⟨paths,hprot⟩:=Bool.and_eq_true_iff.mp bond
  let ps:=normalized net.paths
  have lengths (p : Path) (m : p∈ps) : p.v∈K8.B18Actual.EightPath.reaches fs p.u p.length:=by
    obtain ⟨q,inQ,rfl⟩:=List.mem_map.mp m
    simpa only [step_eq] using of_decide_eq_true (List.all_eq_true.mp paths q inQ)
  have upper:=((DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.anchor_floor (wires ps) F.measure.point F.phase F.pins).trans
      (budget F V.radius_nonneg (V.rho_lt.trans radius_lt_upperRadius).le ps lengths)).trans
    (mul_le_mul_of_nonneg_right (show (charge ps:ℝ)≤(DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.unit:ℝ) by exact_mod_cast of_decide_eq_true fees)
      (sq_nonneg upperRadius))
  have context (w : Window) (member : w∈net.box) : holds F.phase w:=by
    obtain ⟨lo,hi⟩:=of_decide_eq_true (List.all_eq_true.mp hprot w member)
    obtain ⟨l,h⟩:=window F.phase (Lenses.B18Actual.LensWindows.closed fs) (Lenses.B18Actual.LensWindows.frame_bounds (V:=V) F) w.arc
    exact ⟨(show (w.lo:ℝ)≤(lower (Lenses.B18Actual.LensWindows.closed fs) w.arc:ℝ) by exact_mod_cast lo).trans l,
      h.trans (by exact_mod_cast hi)⟩
  have lower:=DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseTree.sound pool known _ net.tree _ _ tree F.phase
    (initialized F.phase start net.box (start_sound F.phase F.positive F.maximum) context)
    (fun i=>context _ (by change net.box.toArray[i.val]∈net.box; simp only [List.getElem_toArray]; exact List.getElem_mem (by simpa using i.isLt))) F.positive
    (fun i=>(F.maximum i).trans (by norm_num [Four.B18Actual.FourAngle.gapCap,Classification.OwnerWindows.maxTurn]))
  exact (not_lt_of_ge upper) lower

end
end DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths
