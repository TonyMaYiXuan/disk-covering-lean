module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Trace

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (cross dot vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical
noncomputable section

private theorem world_path {X Y : Type*} {r : X→X→Prop} {a b : X}
    (world : X→Y) (P : Y→Y→Prop) (step : ∀ {x y},r x y → P (world x) (world y))
    (walk : Relation.ReflTransGen r a b) :
    ∃ (n : ℕ) (z : ℕ→Y),z 0=world a ∧ z n=world b ∧ ∀ k,k<n → P (z k) (z (k+1)) := by
  induction walk with
  | refl => exact ⟨0,fun _=>world a,rfl,rfl,by intro k hk; omega⟩
  | @tail u v _ edge ih =>
    obtain ⟨n,z,h0,hn,hz⟩:=ih
    let y (k : ℕ):=if k=n+1 then world v else z k
    refine ⟨n+1,y,by simpa [y] using h0,by simp [y],?_⟩
    intro k hk
    by_cases top : k=n
    · subst k
      simpa [y,hn] using step edge
    · have hne : k+1≠n+1 := by omega
      have hne' : k≠n+1 := by omega
      simpa only [y,ite_eq_right hne,ite_eq_right hne'] using hz k (by omega)

/-- Converts the finite, increasing chain of complete visible edges to
the original stress path by preserving each physical pair of endpoints. -/
theorem route_of_visible {ι : Type*} [Fintype ι] (D : Drawing ι)
    {ρ : ℝ} (M : StrictModel ρ) (w : Leg (original M).val → ℝ)
    (i : Fin (original M).val.B) (t a N : ℕ)
    (world : ℕ→Point) (anchors : world a=(scaled M).q i ∧ world (a+N+1)=(scaled M).q (afterPin M i t))
    (first last : ι) (flo : D.lo first=a) (lhi : D.hi last=a+N+1)
    (H : Embedded D) (present : ∀ k,a≤k → k<a+N+1 → ∃ e,D.spans k e)
    (vertices : ∀ k,a<k → k<a+N+1 → Free D k ∨ Left D k)
    (start : ∀ e,D.spans a e → D.atHeight e (D.y a)≤D.x a)
    (finish : ∀ e,D.spans (a+N) e → D.atHeight e (D.y (a+N+1))≤D.x (a+N+1))
    (loaded : ∀ e,LoadedStep (scaled M) w (world (D.lo e)) (world (D.hi e)))
    (slopeCone : let s:=scaled M
      let j:=afterPin M i t
      ∀ e,D.slope first≤D.slope e → D.slope e≤D.slope last →
        InRodCone (vsub (s.c (site (.inr (i,true)))) (s.q i))
          (vsub (s.q j) (s.c (site (.inr (j,false))))) (vsub (world (D.hi e)) (world (D.lo e)))) :
    Nonempty (GapRoute M w i t) := by
  let s:=scaled M
  let j:=afterPin M i t
  let U:=vsub (s.c (site (.inr (i,true)))) (s.q i)
  let V:=vsub (s.q j) (s.c (site (.inr (j,false))))
  let P (x y : Point):=LoadedStep s w x y ∧ InRodCone U V (vsub y x)
  have step {x y : ℕ} (h : D.between (D.slope first) (D.slope last) x y) : P (world x) (world y) := by
    obtain ⟨e,rfl,rfl,sl,sr⟩:=h
    exact ⟨loaded e,slopeCone e sl sr⟩
  have walk:=visible_walk D H a N first last flo lhi present vertices start finish
  obtain ⟨n,z,h0,hn,hz⟩:=world_path world P (fun h=>step h) walk
  exact ⟨⟨n,fun k=>z k.val,h0.trans anchors.1,hn.trans anchors.2,
    fun e=>(hz e.val e.isLt).1,fun e=>(hz e.val e.isLt).2⟩⟩

/-- Extract every original edge in order, carrying the final slope at each
vertex when a visible edge persists through more than one height slab. -/
theorem ordered_route_of_visible {ι : Type*} [Fintype ι] (D : Drawing ι)
    {ρ : ℝ} (M : StrictModel ρ) (w : Leg (original M).val → ℝ)
    (i : Fin (original M).val.B) (t a N : ℕ)
    (world : ℕ→Point) (anchors : world a=(scaled M).q i ∧ world (a+N+1)=(scaled M).q (afterPin M i t))
    (axis : Point) (hn : axis≠(0,0))
    (frame : ∀ e,let d:=vsub (world (D.hi e)) (world (D.lo e))
      0<cross axis d ∧ D.slope e=dot axis d/cross axis d)
    (first last : ι) (flo : D.lo first=a) (lhi : D.hi last=a+N+1)
    (H : Embedded D) (present : ∀ k,a≤k → k<a+N+1 → ∃ e,D.spans k e)
    (vertices : ∀ k,a<k → k<a+N+1 → Free D k ∨ Left D k)
    (start : ∀ e,D.spans a e → D.atHeight e (D.y a)≤D.x a)
    (finish : ∀ e,D.spans (a+N) e → D.atHeight e (D.y (a+N+1))≤D.x (a+N+1))
    (loaded : ∀ e,LoadedStep (scaled M) w (world (D.lo e)) (world (D.hi e)))
    (slopeCone : let s:=scaled M
      let j:=afterPin M i t
      ∀ e,D.slope first≤D.slope e → D.slope e≤D.slope last →
        InRodCone (vsub (s.c (site (.inr (i,true)))) (s.q i))
          (vsub (s.q j) (s.c (site (.inr (j,false))))) (vsub (world (D.hi e)) (world (D.lo e)))) :
    ∃ p : GapRoute M w i t,SweepOrder p.z := by
  let R:=D.orderedBetween (D.slope first) (D.slope last)
  obtain ⟨finalSlope,walk⟩:=ordered_walk D H a N first last flo lhi present vertices start finish
  obtain ⟨m,q,h0,hm,successor⟩:=world_path (id : ℕ×ℝ→ℕ×ℝ) R (fun h=>h) walk
  let z (v : Fin (m+1)):=world (q v.val).1
  have data (e : Fin m) :
      ∃ r : ι,D.lo r=(q e.val).1 ∧ D.hi r=(q (e.val+1)).1 ∧ D.slope r=(q (e.val+1)).2 ∧
        (q e.val).2≤(q (e.val+1)).2 ∧ D.slope first≤(q (e.val+1)).2 ∧ (q (e.val+1)).2≤D.slope last:=
    successor e.val e.isLt
  have slope (e : Fin m) : 0<cross axis (rodDelta z e) ∧
      dot axis (rodDelta z e)/cross axis (rodDelta z e)=(q (e.val+1)).2:=by
    obtain ⟨r,rlo,rhi,rsl,_⟩:=data e
    have fact:=frame r
    rw [rlo,rhi] at fact
    exact ⟨fact.1,fact.2.symm.trans rsl⟩
  let p : GapRoute M w i t:=⟨m,z,by
    change world (q 0).1=_
    rw [h0];exact anchors.1,by
    change world (q m).1=_
    rw [hm];exact anchors.2,by
    intro e
    obtain ⟨r,lo,hi,_⟩:=data e
    dsimp only [z]
    change LoadedStep _ _ (world (q e.val).1) (world (q (e.val+1)).1)
    simpa only [lo,hi] using loaded r,by
    dsimp only
    intro e
    obtain ⟨r,lo,hi,sl,_,lb,ub⟩:=data e
    dsimp only [z]
    change InRodCone _ _ (vsub (world (q (e.val+1)).1) (world (q e.val).1))
    simpa only [lo,hi] using slopeCone r (lb.trans_eq sl.symm) (sl.trans_le ub)⟩
  have inc : Monotone (fun v : Fin (m+1)=>(q v.val).2):=by
    apply Fin.monotone_iff_le_succ.mpr
    intro e
    obtain ⟨_,_,_,_,h,_,_⟩:=data e
    exact h
  refine ⟨p,axis,hn,?_,?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro e
    have delta : cross axis (rodDelta z e)=cross axis (z e.succ)-cross axis (z e.castSucc):=by
      dsimp [cross,rodDelta,vsub];ring
    exact sub_pos.mp (delta ▸ (slope e).1)
  · intro e f le
    change dot axis (rodDelta z e)/cross axis (rodDelta z e)≤dot axis (rodDelta z f)/cross axis (rodDelta z f)
    rw [(slope e).2,(slope f).2]
    exact inc (show e.succ≤f.succ by exact Fin.le_def.mpr (Nat.succ_le_succ le))

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
