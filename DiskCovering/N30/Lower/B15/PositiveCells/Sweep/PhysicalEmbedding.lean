module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Axis

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (cross dot sqDist_pos sqNorm sqNorm_nonneg vadd vsmul vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical
noncomputable section

def blend (a b : Point) (t : ℝ) := vadd (vsmul (1-t) a) (vsmul t b)

theorem view_blend (n a b : Point) (t : ℝ) : view n (blend a b t)=blend (view n a) (view n b) t := by
  apply Prod.ext <;> dsimp [view,blend,vsmul,vadd,dot,cross] <;> ring

theorem view_injective {n : Point} (hn : n≠(0,0)) : Function.Injective (view n) := by
  intro a b h
  have hx:=congrArg Prod.fst h
  have hy:=congrArg Prod.snd h
  have ne : 0<sqNorm n := by simpa [sqNorm,sqDist] using sqDist_pos hn
  change dot n a=dot n b at hx
  change cross n a=cross n b at hy
  dsimp only [dot,cross,sqNorm] at hx hy ne
  apply Prod.ext
  · apply mul_left_cancel₀ ne.ne'
    linear_combination n.1*hx-n.2*hy
  · apply mul_left_cancel₀ ne.ne'
    linear_combination n.2*hx+n.1*hy

variable {E : Finset (Point×Point)} {n : Point} {cap : ℝ}

private theorem at_pattern (h : GeneralAxis E n cap) (e : E) (z : ℝ)
    (lo : (ranked h).y ((ranked h).lo e)<z) (hi : z<(ranked h).y ((ranked h).hi e)) :
    ∃ t : ℝ,0<t ∧ t<1 ∧ view n (blend (down E n e) (up E n e) t)=((ranked h).atHeight e z,z) := by
  let D:=ranked h
  let L:=D.point (D.lo e)
  let R:=D.point (D.hi e)
  let t:=(z-L.2)/(R.2-L.2)
  have d : 0<R.2-L.2:=sub_pos.mpr (D.heights (D.ordered e))
  refine ⟨t,div_pos (sub_pos.mpr lo) d,(div_lt_one d).mpr (by linarith only [hi]),?_⟩
  rw [view_blend,←ranked_lo h,←ranked_hi h]
  change blend L R t=(L.1+(z-L.2)*((R.1-L.1)/(R.2-L.2)),z)
  apply Prod.ext <;> dsimp only [blend,vadd,vsmul,t] <;> field_simp [d.ne'] <;> ring

variable {ρ : ℝ} (M : StrictModel ρ)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

theorem vertex_rod (p : Point) (hp : p∈vertices (realEdges (scaled M) w)) :
    ∃ l,0<w l ∧ (p=(scaled M).c (site l) ∨ p=tip (scaled M) l) := by
  rcases Finset.mem_union.mp hp with h|h
  · obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨l,hl,rfl⟩:=(actual_edge _ _ _).mp he
    exact ⟨l,hl,Or.inl rfl⟩
  · obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨l,hl,rfl⟩:=(actual_edge _ _ _).mp he
    exact ⟨l,hl,Or.inr rfl⟩

theorem material (e : realEdges (scaled M) w) (n : Point) :
    ∃ l,0<w l ∧ source (scaled M) l=e.val ∧
      ((down _ n e=(scaled M).c (site l) ∧ up _ n e=tip (scaled M) l) ∨
       (down _ n e=tip (scaled M) l ∧ up _ n e=(scaled M).c (site l))) := by
  obtain ⟨l,hl,he⟩:=(actual_edge _ _ _).mp e.property
  exact ⟨l,hl,he,by simpa only [←he,source] using physical_order _ n e⟩

private theorem interior_rod (e : realEdges (scaled M) w) (n : Point) {t : ℝ} (ht : 0<t) (ht' : t<1) :
    ∃ l u,0<w l ∧ source (scaled M) l=e.val ∧ 0<u ∧ u<1 ∧
      blend (down _ n e) (up _ n e) t=legPoint (scaled M) l u := by
  obtain ⟨l,hl,he,h|h⟩:=material M e n
  · exact ⟨l,t,hl,he,ht,ht',by rw [h.1,h.2]; rfl⟩
  · refine ⟨l,1-t,hl,he,by linarith,by linarith,?_⟩
    rw [h.1,h.2]
    apply Prod.ext <;> dsimp [blend,legPoint,vadd,vsmul] <;> ring

include H in
theorem no_vertex_inside (l : Leg (original M).val) (hl : 0<w l) {t : ℝ} (ht : 0<t) (ht' : t<1) :
    legPoint (scaled M) l t∉vertices (realEdges (scaled M) w) := by
  intro hv
  obtain ⟨k,hk,h|h⟩:=vertex_rod M _ hv
  · by_cases same : site k=site l
    · have sq:=leg_distance (scaled M) l t
      rw [unit_of_positive H l hl,mul_one,h,same] at sq
      simp [sqDist] at sq
      nlinarith only [sq,sq_pos_of_pos ht]
    · have h' := interior_nearest M l ht.le ht' (site k) same
      dsimp only at h'
      rw [h] at h'
      have hzero : sqDist ((scaled M).c (site k)) ((scaled M).c (site k))=0 := by simp [sqDist]
      rw [hzero] at h'
      exact (not_lt_of_ge (sqNorm_nonneg (vsub ((scaled M).c (site k)) ((scaled M).c (site l))))) h'
  · exact tip_not_interior M H k l hk hl ht.le ht' h.symm

include H in
theorem physical_embedded {n : Point} {cap : ℝ} (h : GeneralAxis (realEdges (scaled M) w) n cap)
    (hn : n≠(0,0)) : Embedded (ranked h) := by
  let E:=realEdges (scaled M) w
  let D:=ranked h
  constructor
  · intro e f hne z el eh fl fh eqn
    obtain ⟨t,lt',rt,pt⟩:=at_pattern h e z el eh
    obtain ⟨u,lu,ru,pu⟩:=at_pattern h f z fl fh
    have xy:=view_injective hn (pt.trans ((congrArg (fun v : ℝ=>(v,z)) eqn).trans pu.symm))
    obtain ⟨l,x,hl,he,x0,x1,hx⟩:=interior_rod M e n lt' rt
    obtain ⟨k,y,hk,hf,y0,y1,hy⟩:=interior_rod M f n lu ru
    rw [hx,hy] at xy
    by_cases same : site l=site k
    · have hc:=common_site_intersection M H l k hl hk same x0 y0.le xy
      have eq' : source (scaled M) l=source (scaled M) k := Prod.ext (congrArg (scaled M).c same) hc
      exact hne (Subtype.ext (he.symm.trans (eq'.trans hf)))
    · exact disjoint_sites M l k same x0.le x1 y0.le y1 xy
  · intro e k lk kh eqn
    have bound : k<count E n := kh.trans (rank_lt E n (up_mem E n e))
    obtain ⟨t,lft,rgt,pt⟩:=at_pattern h e (D.y k) (D.heights lk) (D.heights kh)
    have pk : D.point k=view n (world E n k) := by change chart E n _ k=_;rw [chart,ite_eq_left bound]
    rw [eqn] at pt
    have xy:=view_injective hn (pt.trans pk)
    obtain ⟨l,x,hl,_,x0,x1,hx⟩:=interior_rod M e n lft rgt
    rw [hx] at xy
    have mem:=world_mem E n k bound
    exact no_vertex_inside M H l hl x0 x1 (by rw [xy];exact mem)

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
