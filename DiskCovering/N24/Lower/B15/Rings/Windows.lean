module

public import DiskCovering.N24.Lower.B15.Rings.Angles
public import DiskCovering.N24.Lower.B16.PathExclusion

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Windows
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.N24.Lower.Exact.Kernels.RodWindows DiskCovering.Exact.Root.IntegerDifferenceClosure
open B16.StressPacket (V Axis)
open Exact.Certificate.CompactStream

structure Path where
  cap : Pair 15
  walk : List V

structure Window where
  paths : List Path
  iterations : ℕ

def readPath : Reader Path := fun c=>do
  let (i,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 15 c
  let (j,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 15 c
  let (k,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 9 c
  let (w,c) ← readList (DiskCovering.N24.Lower.B15.SharpPacket.readFin 80) c
  return (⟨⟨i,j,k⟩,w⟩,c)
def readWindow : Reader (ℕ×Window) := fun c=>do
  let (idx,c) ← readNat c
  let (n,c) ← readNat c
  let (p,c) ← readList readPath c
  return ((idx,⟨p,n⟩),c)

def base : Table := matrixOfFn fun i j : Fin 15 =>
  if i=j then 0 else if (i.val+1)%15=j.val then 788880-(if j.val=0 then unit else 0)
  else if (j.val+1)%15=i.val then (if i.val=0 then unit else 0) else top

def rods (r : DiskCovering.N24.Lower.B15.Packet.Row) := r.base.rods.flatMap fun g=>g.prices.map (fun p=>(g.witness,p.1))
def Path.check (r : DiskCovering.N24.Lower.B15.Packet.Row) (p : Path) :=
  decide (p.cap.i<p.cap.j ∧ p.cap.k.val≠0 ∧ p.walk.length=p.cap.k.val) &&
    B16.PathExclusion.walkCheck (rods r) (pin15 p.cap.i) p.walk (pin15 p.cap.j)

def Window.bounds (w : Window) := rounds (w.paths.map Path.cap) w.iterations base
def lower (m : Table) (i j : Fin 15) : ℚ :=
  -((read m j i:ℤ):ℚ)/(unit:ℚ)+(if j.val < i.val then 1 else 0)
def upper (m : Table) (i j : Fin 15) : ℚ :=
  ((read m i j:ℤ):ℚ)/(unit:ℚ)+(if j.val < i.val then 1 else 0)
def axisOK (m : Table) (a : Axis) :=
  let i := label15 (a.span.left.val-24)
  let j := label15 (a.span.right.val-24)
  decide (a.span.left=pin15 i ∧ a.span.right=pin15 j ∧ a.bounds.lo≤lower m i j ∧ upper m i j≤a.bounds.hi)

def Window.check (w : Window) (r : DiskCovering.N24.Lower.B15.Packet.Row) :=
  w.paths.all (Path.check r) && r.axes.all (axisOK w.bounds)

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15} {fs : List ℕ}
variable (P : Placed D hb fs)

private theorem step (i j : Fin 15) (h : (i.val+1)%15=j.val) :
    angle P j.val-angle P i.val+(if j.val=0 then 1 else 0)=angle P (i.val+1)-angle P i.val := by
  by_cases seam : j.val=0
  · have e : i.val+1=15 := by have := i.isLt;omega
    simp [seam,e,complete_turn];ring
  · have e : i.val+1=j.val := by have := i.isLt;omega
    simp [seam,e]

theorem base_bounds (hu : D.rho≤comparisonRadius) :
    Bounds (fun i : Fin 15=>(unit:ℝ)*angle P i.val) base := by
  intro i j
  unfold DiskCovering.N24.Lower.Exact.Kernels.RodWindows.read base
  rw [matrixOfFn_get]
  by_cases same : i=j
  · simp [same]
  simp only [same,ite_false]
  by_cases forward : (i.val+1)%15=j.val
  · have eq:=step P i j forward
    have b:=(angle_bounds P hu i.val).2
    simp only [forward,ite_true]
    by_cases w : j.val=0 <;> simp [w,unit] at eq ⊢ <;> linarith
  simp only [forward,ite_false]
  by_cases backward : (j.val+1)%15=i.val
  · have eq:=step P j i backward
    have b:=(angle_bounds P hu j.val).1
    simp only [backward,ite_true]
    by_cases w : i.val=0 <;> simp [w,unit] at eq ⊢ <;> linarith
  simp only [backward,ite_false]
  have low:=monotone_turn P (Nat.zero_le i.val)
  have hi:=monotone_turn P j.isLt.le
  rw [complete_turn] at hi
  norm_num [top,unit]
  linarith only [low,hi]

theorem walk_bounds (r : DiskCovering.N24.Lower.B15.Packet.Row) (w : Window) (ok : w.check r=true)
    (hu : D.rho≤comparisonRadius) (named : pinsOK r fs=true) :
    Bounds (fun i : Fin 15=>(unit:ℝ)*angle P i.val) w.bounds := by
  let Z:=fun i=>B14.PlacedStress.view P.reversed (coords P r i)
  have lengths (e) (he : e∈rods r) : length (vsub (Z e.1) (Z e.2))≤(comparisonQ:ℝ) := by
    obtain ⟨g,hg,mem⟩:=List.mem_flatMap.mp he
    obtain ⟨⟨j,p⟩,hp,rfl⟩:=List.mem_map.mp mem
    obtain ⟨t,lim,rod⟩:=DiskCovering.N24.Lower.B16.pins_have_one_radius D _ g (pins P r named g hg)
    apply le_trans _ hu
    apply length_le_of_sq_le D.radius_nonneg
    change sqDist (B14.PlacedStress.view _ _) (B14.PlacedStress.view _ _)≤_
    rw [B14.PlacedStress.view_dist]
    exact (rod j p hp).le.trans lim
  apply rounds_sound _ _ _ (base_bounds P hu)
  intro p mem
  obtain ⟨a,am,rfl⟩:=List.mem_map.mp mem
  obtain ⟨fine,path⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 a am)
  obtain ⟨order,nonzero,num⟩:=of_decide_eq_true fine
  have walk:=chain_length Z (comparisonQ:ℝ) _ _ a.walk
    (B16.PathExclusion.walk_sound Z lengths _ _ _ path)
  change length (vsub (B14.PlacedStress.view _ (coords P r (pin15 a.cap.i)))
    (B14.PlacedStress.view _ (coords P r (pin15 a.cap.j))))≤_ at walk
  rw [point_at,point_at,num] at walk
  have swap (u v : Point) : length (vsub u v)=length (vsub v u) :=
    by unfold length;congr 1;dsimp [sqNorm,vsub];ring
  rw [swap] at walk
  have A:=chord_alternative nonzero (turn_range P _ _ order) walk
  dsimp [DiskCovering.N24.Lower.Exact.Kernels.RodWindows.Alternative]
  rcases A with a|b
  · left;unfold turnCap at a;push_cast at a;norm_num [unit] at a ⊢;linarith
  · right;unfold turnCap at b;push_cast at b ⊢;norm_num [unit] at b ⊢;linarith

theorem axes {g : Graph} (P : Placed D hb g.faces) (i : Fin 970) (w : Window)
    (ok : w.check (signed i)=true) (hu : D.rho≤comparisonRadius)
    (named : pinsOK (signed i) g.faces=true) : Angles P i := by
  intro a mem
  rw [signed_spans i] at mem
  obtain ⟨b,bm,rfl⟩:=List.mem_map.mp mem
  have h := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 b bm)
  let x:=label15 (b.span.left.val-24)
  let y:=label15 (b.span.right.val-24)
  have hw:=walk_bounds P (signed i) w ok hu named
  obtain ⟨l,r,lo,hi⟩:=h
  let t:=angle P x.val
  let u:=angle P y.val+(if y.val < x.val then 1 else 0)
  have lowerBound:=hw y x
  have upperBound:=hw x y
  have A : (lower w.bounds x y:ℝ)≤u-t ∧ u-t≤(upper w.bounds x y:ℝ) := by
    dsimp [lower,upper,u,t]
    split_ifs <;> push_cast <;> norm_num [unit] at lowerBound upperBound ⊢ <;> constructor <;> linarith
  apply B14.PlacedStress.axis_sound b ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp (signed_checked i)).1) b bm)
    (u:=t) (v:=u)
  · rw [l];exact point_at P _ x
  · rw [r]
    change B14.PlacedStress.view P.reversed (coords P (signed i) (pin15 y)) = boundaryPoint u
    rw [point_at]
    dsimp only [u]
    split_ifs <;> simp [boundaryPoint_period_one]
  · exact ⟨le_trans (by exact_mod_cast lo) A.1,le_trans A.2 (by exact_mod_cast hi)⟩

end
end DiskCovering.N24.Lower.B15.Rings.Windows
