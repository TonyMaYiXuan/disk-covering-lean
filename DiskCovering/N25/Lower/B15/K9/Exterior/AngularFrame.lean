module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Relabel
public import DiskCovering.N25.Lower.B15.K9.Exterior.AngularPatch

@[expose] public section

/-! An arbitrary direction on the nine shell edges reverses the halfstep
order together with the plane. The signed total in the priced frame is one. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Pocket DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch
open scoped BigOperators

abbrev Map := DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9

def rim (k : Nat) : Fin 9 := ⟨k%9,by omega⟩
def atom (k : Nat) : Fin 18 := ⟨k%18,by omega⟩
def halfAt (m : Map) (k : Nat) : Fin 18 :=
  if m.reversed then atom (2*m.shift.val+35-k%18) else atom (2*m.shift.val+k%18)
def beginning (m : Map) (s : Fin 9) (n : Nat) : Fin 9 :=
  if m.reversed then DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m (atStep s n) else DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m s

theorem perm_injective (m : Map) : Function.Injective (fun i : Fin 18 => halfAt m i.val) := by
  intro i j eqn
  have h := congrArg Fin.val eqn
  have := i.isLt
  have := j.isLt
  have := m.shift.isLt
  apply Fin.ext
  cases b : m.reversed <;> simp [halfAt,atom,b] at h <;> omega

noncomputable def exchange (m : Map) : Fin 18 ≃ Fin 18 :=
  Equiv.ofBijective (fun i => halfAt m i.val) ⟨perm_injective m,Finite.surjective_of_injective (perm_injective m)⟩

private def reverseRange (n : Nat) : Fin n ≃ Fin n where
  toFun i := ⟨n-1-i.val,by have := i.isLt; omega⟩
  invFun i := ⟨n-1-i.val,by have := i.isLt; omega⟩
  left_inv i := Fin.ext (by have := i.isLt; simp; omega)
  right_inv i := Fin.ext (by have := i.isLt; simp; omega)

theorem reverse_sum (n : Nat) (f : Nat→ℝ) :
    (∑ k∈Finset.range n,f (n-1-k))=∑ k∈Finset.range n,f k := by
  calc
    _ = ∑ i : Fin n,f ((reverseRange n) i).val := (Fin.sum_univ_eq_sum_range _ n).symm
    _ = ∑ i : Fin n,f i.val := Equiv.sum_comp (reverseRange n) (fun i => f i.val)
    _ = _ := Fin.sum_univ_eq_sum_range f n

def atEdge (m : Map) (s : Fin 9) := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel m s

/-- One raw path, beginning at the correct end of a reflected pocket.
Offsets 0 and 1 respectively retain all halfsteps or remove the two shoulders. -/
theorem index_interval (m : Map) (s : Fin 9) (n off k : Nat) (_hn : n≤9)
    (bound : off≤n) (hk : k<2*n-2*off) :
    halfAt m (2*s.val+off+k)=
      atom (2*(beginning m s n).val+off+(if m.reversed then 2*n-2*off-1-k else k)) := by
  apply Fin.ext
  have := m.shift.isLt
  have := s.isLt
  cases h : m.reversed <;>
    simp only [halfAt,atom,beginning,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,atStep,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,h,
      Bool.false_eq_true,ite_false,ite_true,Fin.val_mk] <;> omega

theorem index_side (m : Map) (i : Fin 9) (h : Bool) :
    halfAt m (2*i.val+(if h then 0 else 1))=
      atom (2*(atEdge m i).val+(if m.reversed then (if h then 1 else 0) else (if h then 0 else 1))) := by
  apply Fin.ext
  have := m.shift.isLt
  have := i.isLt
  cases b : m.reversed <;> cases h <;>
    simp only [atEdge,halfAt,atom,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,nextShell,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,b,
      Bool.false_eq_true,ite_false,ite_true,Fin.val_mk] <;> omega

theorem edge_interval (m : Map) (s : Fin 9) (n k : Nat) (_hn : n≤9) (hk : k<n) :
    atEdge m (atStep s k)=atStep (beginning m s n) (if m.reversed then n-1-k else k) := by
  apply Fin.ext
  have := m.shift.isLt
  have := s.isLt
  cases h : m.reversed <;>
    simp only [atEdge,beginning,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,atStep,nextShell,
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,h,Bool.false_eq_true,ite_false,ite_true,Fin.val_mk] <;> omega

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock) (P : Core.NineCore.Actual.Parameters C)
    (m : Map)

def raw (h : Fin 18) : ℝ := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.half C D P 0 h.val
def step (k : Nat) : ℝ := raw C D P (halfAt m k)
def run (s : Fin 9) (offset count : Nat) : ℝ :=
  ∑ k∈Finset.range count,step C D P m (2*s.val+offset+k)

theorem raw_step (s : Fin 9) (t : Nat) :
    raw C D P (atom (2*s.val+t))=DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.half C D P s t := by
  have mod2 : (2*s.val+t)%18%2=t%2 := by omega
  have ix : atStep 0 ((2*s.val+t)%18/2)=atStep s (t/2) := by
    apply Fin.ext
    change (0+(2*s.val+t)%18/2)%9=(s.val+t/2)%9
    omega
  simp only [raw,atom,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.half,Fin.val_mk,mod2,ix]

theorem step_interval (s : Fin 9) (n off : Nat) (hn : n≤9) (ho : off≤n) :
    run C D P m s off (2*n-2*off)=DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.run C D P (beginning m s n) off (2*n-2*off) := by
  let cnt := 2*n-2*off
  let f := fun k : Nat => DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.half C D P (beginning m s n) (off+k)
  have h : run C D P m s off cnt=∑ k∈Finset.range cnt,f (if m.reversed then cnt-1-k else k) := by
    apply Finset.sum_congr rfl
    intro k hk
    change raw C D P (halfAt m (2*s.val+off+k))=_
    rw [index_interval m s n off k hn ho (Finset.mem_range.mp hk),Nat.add_assoc,raw_step]
  rw [h]
  cases b : m.reversed
  · simp only [Bool.false_eq_true,ite_false]; rfl
  · simp only [ite_true]; exact reverse_sum cnt f

theorem at_zero (i : Fin 9) : atStep i 0=i := by apply Fin.ext; simp [atStep]

theorem side (i : Fin 9) (first : Bool) :
    step C D P m (2*i.val+(if first then 0 else 1))=
      if (if m.reversed then !first else first) then DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.x C D P (atEdge m i)
      else DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.y C D P (atEdge m i) := by
  rw [step,index_side,raw_step]
  cases b : m.reversed <;> cases first <;> simp [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.half,at_zero]

def arc (i : Fin 9) := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.arc C D P (atEdge m i)
def owner (i : Fin 9) := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.owner C D P (atEdge m i)

theorem half_caps (i : Fin 9) (first : Bool) : |step C D P m (2*i.val+(if first then 0 else 1))|≤
    DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (arc C D P m i)/2 := by
  rw [side]
  have h := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.halfsteps C D P (atEdge m i)
  cases m.reversed <;> cases first <;> first | exact h.1 | exact h.2

theorem edge_injective (g : Map) : Function.Injective (atEdge g) := by
  intro i j eqn
  have h := congrArg Fin.val eqn
  have := i.isLt
  have := j.isLt
  have := g.shift.isLt
  apply Fin.ext
  cases hz : g.reversed <;> simp [atEdge,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,nextShell,
    DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hz] at h <;> omega

theorem winding :
    (∑i : Fin 9,(step C D P m (2*i.val)+step C D P m (2*i.val+1)))=1 := by
  let e := Equiv.ofBijective (atEdge m) ⟨edge_injective m,Finite.surjective_of_injective (edge_injective m)⟩
  calc
    _ = ∑i : Fin 9,(DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.x C D P (e i)+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.y C D P (e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have a := side C D P m i true
      have b := side C D P m i false
      cases hr : m.reversed <;> simp only [hr,Bool.false_eq_true,ite_false,ite_true,
        Bool.not_true,Bool.not_false, Nat.add_zero] at a b <;> rw [a,b] <;>
        first | rfl | exact add_comm _ _
    _ = _ := (Equiv.sum_comp e (fun i => DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.x C D P i+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.y C D P i)).trans (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.winding C D P)

theorem group_caps (s : Fin 9) (n : Nat) (hn : n≤9) (nz : 0<n)
    (one : ∀k,k<n → owner C D P m (atStep s k)=owner C D P m s) :
    |run C D P m s 0 (2*n)|≤DiskCovering.Energy.SupportCapacity.G Residual.Capacity.upper (arc C D P m s) ∧
    |run C D P m s 1 (2*n-2)|≤DiskCovering.Energy.SupportCapacity.D Residual.Capacity.upper (arc C D P m s) := by
  have all (k : Nat) (hk : k<n) :
      DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.owner C D P (atStep (beginning m s n) k)=owner C D P m s := by
    let j := if m.reversed then n-1-k else k
    have hj : j<n := by cases h : m.reversed <;> simp [j,h] <;> omega
    have e := edge_interval m s n j hn hj
    have rev : (if m.reversed then n-1-j else j)=k := by
      cases h : m.reversed <;> simp [j,h]
      omega
    rw [rev] at e
    rw [←e]
    exact one j hj
  have caps := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.repeated_caps C D P (beginning m s n) n nz (owner C D P m s) all
  have a := step_interval C D P m s n 0 hn (by omega)
  have b := step_interval C D P m s n 1 hn (by omega)
  simp only [Nat.mul_zero,Nat.sub_zero] at a
  simp only [Nat.mul_one] at b
  rw [a,b]
  exact caps

def near (m : Map) (b : Bool) := if m.reversed then !b else b
def inStep (i : Fin 9) (b : Bool) := if b then step C D P m (2*(prevShell i).val+1) else -step C D P m (2*i.val)

theorem incident_edge (i : Fin 9) (b : Bool) :
    atEdge m (incident i b)=incident (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i) (near m b) := by
  apply Fin.ext
  have := i.isLt
  have := m.shift.isLt
  cases h : m.reversed <;> cases b <;>
    simp only [atEdge,incident,near,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,nextShell,prevShell,
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,h,Bool.false_eq_true,ite_false,ite_true,Bool.not_true,
      Bool.not_false,Fin.val_mk] <;> omega

theorem inStep_eq (i : Fin 9) (b : Bool) : inStep C D P m i b =
    if m.reversed then -DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incoming C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i) (near m b)
    else DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incoming C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i) (near m b) := by
  have a := side C D P m i true
  have p := side C D P m (prevShell i) false
  have ra := incident_edge m i false
  have rp := incident_edge m i true
  cases hz : m.reversed <;> cases b <;>
    simp only [inStep,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incoming,near,hz,ite_true,Bool.false_eq_true,ite_false,
      Bool.not_true,Bool.not_false,Nat.add_zero,incident] at a p ra rp ⊢ <;>
    simp only [a,p,ra,rp,neg_neg]

theorem prefix_run (s : Fin 9) (n : Nat) :
    DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.run C D P s 0 (2*n)=DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Pocket.«prefix» C D P s n := by
  induction n with
  | zero => simp [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.run,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Pocket.«prefix»]
  | succ n ih =>
    have left : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.half C D P s (2*n)=DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.x C D P (atStep s n) := by
      simp [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.half,show (2*n)%2=0 by omega,show 2*n/2=n by omega]
    have right : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.half C D P s (2*n+1)=DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.y C D P (atStep s n) := by
      simp [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.half,show (2*n+1)/2=n by omega]
    simp only [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.run,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Pocket.«prefix»,Nat.zero_add] at ih ⊢
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    rw [left,right,ih]
    ring

theorem first_point (s : Fin 9) (n : Nat) :
    atStep (beginning m s n) 0=(if m.reversed then DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m (atStep s n) else DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m s) := at_zero _

theorem last_point (s : Fin 9) (n : Nat) (_hn : n≤9) :
    atStep (beginning m s n) n=(if m.reversed then DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m s else DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m (atStep s n)) := by
  apply Fin.ext
  have := s.isLt
  have := m.shift.isLt
  cases hr : m.reversed <;>
    simp only [beginning,atStep,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr,
      Bool.false_eq_true,ite_false,ite_true,Fin.val_mk] <;> omega

theorem pocket_caps (s : Fin 9) (n : Nat) (lo : 2≤n) (hi : n≤7)
    (f : folds (Core.NineCore.Actual.actualFaces C D P) (beginning m s n) 0 n 6=true)
    (l r : Bool) :
    let j := atStep s n
    let a := arc C D P m (incident s l)
    let b := arc C D P m (incident j r)
    |run C D P m s 0 (2*n)|≤(DiskCovering.Energy.SupportCapacity.H Residual.Capacity.upper a+
      DiskCovering.Energy.SupportCapacity.H Residual.Capacity.upper b)/2 ∧
    |inStep C D P m s l+run C D P m s 0 (2*n)-inStep C D P m j r|≤
      (DiskCovering.Energy.SupportCapacity.C Residual.Capacity.upper a+DiskCovering.Energy.SupportCapacity.C Residual.Capacity.upper b)/2 := by
  dsimp only
  have steps := step_interval C D P m s n 0 (by omega) (by omega)
  simp only [Nat.mul_zero,Nat.sub_zero,prefix_run] at steps
  simp only [steps,inStep_eq,arc,incident_edge]
  have v := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.pocket_caps C D P (beginning m s n) n lo hi f
    (if m.reversed then near m r else near m l) (if m.reversed then near m l else near m r)
  dsimp only at v
  have z : «prefix» C D P (beginning m s n) 0=0 := by simp [«prefix»]
  rw [first_point,last_point m s n (by omega),z,sub_zero] at v
  cases rev : m.reversed
  · simpa only [rev,Bool.false_eq_true,ite_false] using v
  · simp only [rev,ite_true] at v ⊢
    constructor
    · simpa only [add_comm] using v.1
    · convert v.2 using 1 <;> (congr 1; ring)

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame
