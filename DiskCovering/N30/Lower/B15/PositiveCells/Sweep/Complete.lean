module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Cone

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (cross dot vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

include H in
/-- The rightmost horizontal intersection constructs the facing-rod cone
route in the physical limiting embedding. Heights are separated by a rotation
of coordinates. No transition in the walk changes an original rod endpoint. -/
theorem ordered_isolated_route (i : Fin (original M).val.B) (t : ℕ) (room : t≤(original M).val.B)
    (two : 2≤(original M).val.B) (positive : 0<sweep M i t) (short : sweep M i t<Real.pi/2)
    (uq : ∀ k,(scaled M).q k=(scaled M).q i → k=i)
    (vr : ∀ k,(scaled M).q k=(scaled M).q (afterPin M i t) → k=afterPin M i t)
    (hi : 0<radialWeight (scaled M) w i)
    (hj : 0<radialWeight (scaled M) w (afterPin M i t))
    (empty : ∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) :
    ∃ p : GapRoute M w i t,SweepOrder p.z := by
  classical
  let s:=scaled M
  let j:=afterPin M i t
  let p:=s.q i
  let q:=s.q j
  let leftOwner:=s.c (site (.inr (i,true)))
  let rightOwner:=s.c (site (.inr (j,false)))
  let U:=vsub leftOwner p
  let V:=vsub q rightOwner
  let E:=realEdges s w
  obtain ⟨n,F,sep⟩:=generic_frame M H i t room two positive short uq vr hi hj empty
  let A:=prepared_axis M H n sep
  let D:=ranked A
  let a:=rank E n p
  let b:=rank E n q
  have p_mem : p∈vertices E:=pin_mem M H i hi
  have q_mem : q∈vertices E:=pin_mem M H j hj
  have left : D.point a=view n p:=ranked_at A p_mem
  have right : D.point b=view n q:=ranked_at A q_mem
  have n_ne : n≠(0,0) := by
    intro nz
    have hp:=F.first_side
    simp [nz,view,dot] at hp
  have ord : a<b := D.heights.lt_iff_lt.mp (by
    change (D.point a).2<(D.point b).2
    rw [left,right]
    exact F.height_order)
  let N:=b-a-1
  have b_eq : a+N+1=b := by dsimp [N];omega
  have hpL:= (end_sides_of_unique M H i hi two uq).2.2.2.2.2
  have hpR:= (end_sides_of_unique M H j hj two vr).2.2.2.2.1
  let f:E:=edgeOf M (.inr (i,true)) hpL
  let g:E:=edgeOf M (.inr (j,false)) hpR
  have lf : down E n f=p ∧ up E n f=leftOwner := by
    have hfalse : ¬(view n leftOwner).2<(view n p).2:=not_lt_of_ge F.first_up.le
    change ((if (view n leftOwner).2<(view n p).2 then leftOwner else p)=p ∧
      (if (view n leftOwner).2<(view n p).2 then p else leftOwner)=leftOwner)
    simp [hfalse]
  have rt : down E n g=rightOwner ∧ up E n g=q := by
    have htrue : (view n rightOwner).2<(view n q).2:=F.last_up
    change ((if (view n rightOwner).2<(view n q).2 then rightOwner else q)=rightOwner ∧
      (if (view n rightOwner).2<(view n q).2 then q else rightOwner)=q)
    simp [htrue]
  have lo_eq (e : E) : D.lo e=rank E n (down E n e):=by dsimp only [D,ranked]
  have hi_eq (e : E) : D.hi e=rank E n (up E n e):=by dsimp only [D,ranked]
  have fl : D.lo f=a:=(lo_eq f).trans (congrArg (rank E n) lf.1)
  have gh : D.hi g=b:=(hi_eq g).trans (congrArg (rank E n) rt.2)
  have cloud_lo (e : E) : world E n (D.lo e)=down E n e:=by rw [lo_eq];exact world_rank E n (down_mem E n e) sep
  have cloud_hi (e : E) : world E n (D.hi e)=up E n e:=by rw [hi_eq];exact world_rank E n (up_mem E n e) sep
  have eU : vsub (world E n (D.hi f)) (world E n (D.lo f))=U := by rw [cloud_hi,cloud_lo,lf.1,lf.2]
  have eV : vsub (world E n (D.hi g)) (world E n (D.lo g))=V := by rw [cloud_hi,cloud_lo,rt.1,rt.2]
  have step (e : E) : LoadedStep s w (world E n (D.lo e)) (world E n (D.hi e)) := by
    rw [cloud_lo,cloud_hi]
    obtain ⟨l,hl,_,h⟩:=material M e n
    refine ⟨l,hl,?_⟩
    rcases h with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h.2,h.1⟩
  apply ordered_route_of_visible D M w i t a N (world E n)
    ⟨world_rank E n p_mem sep,by rw [b_eq];exact world_rank E n q_mem sep⟩
    n n_ne (fun e=>graph_delta A e) f g fl (gh.trans b_eq.symm) (physical_embedded M H A n_ne)
  · intro k lo up
    rw [b_eq] at up
    exact physical_slabs M H A i j hi hj k lo up
  · intro k lo up
    rw [b_eq] at up
    exact vertex_split M H A i j F hi hj k lo up
  · intro e cover
    exact rightmost_at_pin M A i p_mem F.first_side e cover.1 cover.2.le
  · intro e cover
    rw [b_eq]
    dsimp only [D] at cover
    have h1 : (ranked A).lo e≤b:=b_eq ▸ (cover.1.trans (Nat.le_succ _))
    have h2 : b≤(ranked A).hi e:=b_eq ▸ cover.2
    dsimp only [b,q,j,s,E] at h1 h2 ⊢
    exact rightmost_at_pin M A j q_mem F.last_side e h1 h2
  · exact step
  · dsimp only
    intro e lo up
    have du:=graph_delta A f
    have dv:=graph_delta A g
    have de:=graph_delta A e
    change 0<(view n (vsub (world E n (D.hi f)) (world E n (D.lo f)))).2 ∧ D.slope f=_ at du
    change 0<(view n (vsub (world E n (D.hi g)) (world E n (D.lo g)))).2 ∧ D.slope g=_ at dv
    change 0<(view n (vsub (world E n (D.hi e)) (world E n (D.lo e)))).2 ∧ D.slope e=_ at de
    rw [eU] at du
    rw [eV] at dv
    rw [du.2,de.2] at lo
    rw [dv.2,de.2] at up
    exact world_cone n_ne du.1 dv.1 de.1 lo up

include H in
theorem isolated_route (i : Fin (original M).val.B) (t : ℕ) (room : t≤(original M).val.B)
    (two : 2≤(original M).val.B) (positive : 0<sweep M i t) (short : sweep M i t<Real.pi/2)
    (uq : ∀ k,(scaled M).q k=(scaled M).q i → k=i)
    (vr : ∀ k,(scaled M).q k=(scaled M).q (afterPin M i t) → k=afterPin M i t)
    (hi : 0<radialWeight (scaled M) w i)
    (hj : 0<radialWeight (scaled M) w (afterPin M i t))
    (empty : ∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) :
    Nonempty (GapRoute M w i t) := by
  obtain ⟨p,_⟩:=ordered_isolated_route M H i t room two positive short uq vr hi hj empty
  exact ⟨p⟩

include hB H in
theorem physical_route (i : Fin (original M).val.B) (t : ℕ) (ht : 2≤t) (ht' : t≤7)
    (hi : 0<radialWeight (scaled M) w i)
    (hj : 0<radialWeight (scaled M) w (afterPin M i t))
    (empty : ∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) :
    Nonempty (GapRoute M w i t) := by
  have card : (original M).val.B=15:=by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  exact isolated_route M H i t (by omega) (by omega) (gap_pos M hB i t (by omega))
    (short_positive_gap M hB H i t (by omega) empty)
    (fun _ eq=>positive_switch_injective M hB eq) (fun _ eq=>positive_switch_injective M hB eq) hi hj empty

include hB H in
/-- Every one of the fifteen original switches carries strictly positive
radial reaction in the same face-resolved stress at the global minimum. -/
theorem all_pins : ∀ i,0<radialWeight (scaled M) w i :=
  all_switches_of_routes M hB H (physical_route M hB H)

include hB H in
theorem all_original_endpoints (i : Fin (original M).val.B) :
    let s:=scaled M
    let a:=s.c (site (.inr (i,false)))
    let b:=s.c (site (.inr (i,true)))
    sqDist (s.q i) a=1 ∧ sqDist (s.q i) b=1 ∧ cross (s.q i) a<0 ∧ 0<cross (s.q i) b ∧
      0<w (.inr (i,false)) ∧ 0<w (.inr (i,true)) :=
  positive_end_sides M hB H i (all_pins M hB H i)

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
