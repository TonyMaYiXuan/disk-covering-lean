module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.VertexLevels

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (cross dot sqDist_pos sqNorm vsub)
open Filter
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical Topology
noncomputable section

def tilt (n : Point) (t : ℝ) : Point := (n.1-t*n.2,n.2+t*n.1)

private theorem tilt_ne (n a b : Point) (hn : n≠(0,0)) (hne : a≠b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),(view (tilt n t) a).2≠(view (tilt n t) b).2 := by
  let d:=vsub a b
  have eqn (t : ℝ) : (view (tilt n t) a).2-(view (tilt n t) b).2=cross n d-t*dot n d := by
    dsimp [view,tilt,d,vsub,cross,dot]; ring
  by_cases h : cross n d=0
  · have n2 : 0<sqNorm n := by simpa [sqNorm,sqDist] using sqDist_pos hn
    have d2 : 0<sqNorm d := sqDist_pos hne
    have det : dot n d^2+cross n d^2=sqNorm n*sqNorm d := by dsimp [dot,cross,sqNorm]; ring
    have hd : dot n d≠0 := by intro z; rw [h,z] at det; nlinarith only [det,mul_pos n2 d2]
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    intro z
    have eq':=eqn t
    rw [z,sub_self,h] at eq'
    exact (mul_ne_zero ht'.ne' hd) (by linarith)
  · have cont : ContinuousAt (fun t : ℝ=>cross n d-t*dot n d) 0 := by fun_prop
    have hn' : (fun t : ℝ=>cross n d-t*dot n d) 0≠0 := by simpa using h
    have ev := cont.eventually_ne hn'
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with t ht
    intro z
    exact ht (by rw [←eqn,z,sub_self])

theorem pick_direction (verts : Finset Point) (base : Point) (hn : base≠(0,0))
    (P : Point → Prop) (valid : ∀ᶠ t in 𝓝[>] (0:ℝ),P (tilt base t)) :
    ∃ n,P n ∧ Set.InjOn (fun x => (view n x).2) (verts : Set Point) := by
  have separate (a b : verts) : ∀ᶠ t in 𝓝[>] (0:ℝ), a.val≠b.val →
      (view (tilt base t) a.val).2≠(view (tilt base t) b.val).2 := by
    by_cases he : a.val=b.val
    · exact Filter.Eventually.of_forall (fun _ h => (h he).elim)
    · exact (tilt_ne base a.val b.val hn he).mono (fun _ h _ => h)
  have allpairs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a b : verts,a.val≠b.val →
      (view (tilt base t) a.val).2≠(view (tilt base t) b.val).2 :=
    eventually_all.mpr (fun a => eventually_all.mpr (separate a))
  obtain ⟨t,hP,sep⟩:=(valid.and allpairs).exists
  refine ⟨tilt base t,hP,?_⟩
  intro a ha b hb e
  by_contra ne
  exact sep ⟨a,ha⟩ ⟨b,hb⟩ ne e

/-- A drawing can be swept along a generic direction while preserving any
finite family of strict geometric tests on the original axis. It changes
only the coordinate axes and leaves every physical point fixed. -/
theorem general_direction (verts : Finset Point) (base : Point) (hn : base≠(0,0))
    (U : Set Point) (ho : IsOpen U) (hbase : base∈U) :
    ∃ n∈U,Set.InjOn (fun x => (view n x).2) (verts : Set Point) := by
  classical
  have c : ContinuousAt (tilt base) 0 := by fun_prop [tilt]
  have hb : tilt base 0∈U := by simpa [tilt] using hbase
  have ev := c.eventually (ho.mem_nhds hb)
  exact pick_direction verts base hn (fun n=>n∈U) (ev.filter_mono nhdsWithin_le_nhds)

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
