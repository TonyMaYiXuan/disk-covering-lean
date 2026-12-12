module

public import DiskCovering.N25.Lower.B15.K8.Annulus.OuterGeometry
public import DiskCovering.N25.Lower.B15.DoubleFan.Central

@[expose] public section

/-! The shorter deep fan owns two, three, or four successive rim edges.
Shifting or reversing the shell determines its first edge and which original
deep label realizes that fan. -/
namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.CentralChart
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Enumeration
open DiskCovering.N25.Lower.B15.DoubleFan
open DoubleFan.Balanced (Shell Anchor Site)

def sh (m : CyclicMap 8) (i : Shell) := rim m i+1

def e (m : CyclicMap 8) (i : Shell) := if m.reversed then rim m i else sh m i

def sourceStart (k : Shell) (l : Fin 5) : Shell := if l.val≤2 then k else k+Fin.ofNat 8 (l.val+2)

def shorter (l : Fin 5) : Fin 5 := if l.val≤2 then l else ⟨4-l.val,by omega⟩

def cap (m : CyclicMap 8) (k : Shell) (l : Fin 5) : Shell :=
  if m.reversed then m.shift-(sourceStart k l+Fin.ofNat 8 ((shorter l).val+1))
  else sourceStart k l-m.shift-1

def flag (l : Fin 5) (v : Bool) := if l.val≤2 then v else !v

def colorAt (p : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Pattern) (v : Bool) (i : Shell) : Bool :=
  if p.side i then !v else v

private theorem side_index (m : CyclicMap 8) (k i : Shell) (l : Fin 5) :
    decide ((e m i-k).val<l.val+2)=
      if l.val≤2 then !(decide ((shorter l).val+2≤(i-cap m k l).val))
      else decide ((shorter l).val+2≤(i-cap m k l).val) := by
  have := m.shift.isLt; have := i.isLt; have := k.isLt; have := l.isLt
  cases hm : m.reversed <;> by_cases hl : l.val≤2 <;>
    simp [e,sh,rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,cap,sourceStart,shorter,hl,hm,Fin.val_add,Fin.val_sub,
      ← decide_not]
    <;> omega

theorem hits_ends (m : CyclicMap 8) (i : Shell) :
    (sh m i=e m i ∧ sh m (i+1)=e m i+1) ∨
    (sh m i=e m i+1 ∧ sh m (i+1)=e m i) := by
  have hn := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.rim_next m i
  cases h : m.reversed
  · left
    simp [sh,e,h,hn,add_assoc]
  · right
    simp [sh,e,h,hn]

private theorem near (m : CyclicMap 8) (i : Shell) : DoubleFan.Central.near (sh m i) (sh m (i+1)) := by
  have step : ∀j : Shell, DoubleFan.Central.near j (j+1) ∧ DoubleFan.Central.near (j+1) j := by decide +kernel
  rcases hits_ends m i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact (step _).1
  · exact (step _).2

def deepLabel (v t : Bool) : DoubleFan.Central.V := if (if t then !v else v) then 8 else 9

structure Arrangement (G : DoubleFan.Central.Patch) (m : CyclicMap 8) where
  base : Shell
  width : Fin 5
  first : Bool
  small : width.val≤2
  core : ∀ i, let b := decide (width.val+2≤(i-base).val)
    G.graph (DoubleFan.Central.shell (sh m i)) (deepLabel first b) ∧
    G.graph (DoubleFan.Central.shell (sh m (i+1))) (deepLabel first b)

noncomputable section
theorem shorter_fan (G : DoubleFan.Central.Patch) (m : CyclicMap 8) : Nonempty (Arrangement G m) := by
  obtain ⟨k,l,run⟩ := G.two_runs
  let width := shorter l
  let first := flag l (G.color k)
  refine ⟨⟨cap m k l,width,first,?_,?_⟩⟩
  · dsimp only [width,shorter]
    split_ifs with h
    · exact h
    · change 4 - l.val ≤ 2
      omega
  intro i
  let q := e m i-k
  have eqn := run q
  have add : k+q=e m i := by dsimp [q]; abel
  rw [add] at eqn
  let inside := decide (q.val<l.val+2)
  have color : G.color (e m i)=if inside then G.color k else !(G.color k) := by
    dsimp only [inside]
    by_cases h : q.val<l.val+2
    · simp [h,eqn.mpr h]
    · have hne : G.color (e m i)≠G.color k := fun hh=>h (eqn.mp hh)
      cases x : G.color (e m i) <;> cases y : G.color k <;> simp_all
  let b := decide (width.val+2≤(i-cap m k l).val)
  have label : deepLabel first b=(if G.color (e m i) then 8 else 9) := by
    have side := side_index m k i l
    change inside=_ at side
    rw [color,side]
    dsimp only [b,width,first,deepLabel,flag]
    split_ifs <;> simp_all
  have pay : G.both (e m i) (if G.color (e m i) then 8 else 9) := by
    cases hc : G.color (e m i)
    · exact (G.color_zero _).mp hc
    · exact (G.color_one _).mp hc
  change G.graph _ (deepLabel first b) ∧ G.graph _ (deepLabel first b)
  rw [label]
  rcases hits_ends m i with ⟨a,d⟩|⟨a,d⟩ <;> rw [a,d]
  · exact pay
  · exact pay.symm

theorem rim_touch (G : DoubleFan.Central.Patch) (m : CyclicMap 8) (i : Shell) :
    G.graph (DoubleFan.Central.shell (sh m i)) (DoubleFan.Central.shell (sh m (i+1))) :=
  (G.shellEdges _ _).mpr (near m i)

theorem two_deep (G : DoubleFan.Central.Patch) (v a b : Bool) (ne : a≠b) :
    G.graph (deepLabel v a) (deepLabel v b) := by
  cases v <;> cases a <;> cases b <;> first | contradiction | exact G.joint | exact G.symm _ _ G.joint

end
end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.CentralChart
