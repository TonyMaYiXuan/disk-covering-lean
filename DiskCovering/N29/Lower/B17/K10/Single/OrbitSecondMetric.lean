module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFrontier
public import DiskCovering.N29.Lower.B17.RadialCycle

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Frontier
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset wire word)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsmul vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.VariableRadius B17Unit22.SecondMetric B17Unit22.DeepCircle B17Unit22.SwitchMatrix
open scoped Classical

abbrev Seam:=Fin 10×Fin 10
def newLinks (seams : Array Seam) := (List.finRange seams.size).flatMap (fun i=>
  [(85+i.val,34+(seams[i.val]).1.val),(85+i.val,34+(seams[i.val]).2.val)])
def network (w : Central.Classification.SeventeenCentral.SourceRods.Word) (seams : Array Seam) :=
  (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w).filter (fun a=>decide (a.1<85 ∧ a.2<85)) ++ newLinks seams
def radiusCuts (seams : Array Seam) : List B17Unit22.VariableRadius.RadialBox.Cut :=
  (List.finRange seams.size).map (fun i=>⟨85+i.val,⟨B17Unit22.SecondMetric.outerRadius-2,B17Unit22.SecondMetric.outerRadius-2⟩⟩)

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover} {E : EarOffset (origins D hb) C.frame C.cumulative}
variable {p : Central.Classification.SeventeenCentral.Catalog.Pose} {F : Frame D S}

def seams (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F C) (p : Central.Classification.SeventeenCentral.Catalog.Pose) : Array Seam :=
  Array.ofFn (fun i : Fin W.row.walk.length=>let s:=W.row.walk.get i
    (networkIndex C.pose p s.a,networkIndex C.pose p s.b))

def combined (U : Aligned F C E p) (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F C) (k : Nat) :=
  if h:85≤k ∧ k-85<W.row.walk.length then point W p ⟨k-85,h.2⟩ else U.drawn.points k

private theorem original_point (U : Aligned F C E p) (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F C) (k : Nat) (hk : k<85) :
    combined U W k=U.drawn.points k := by simp [combined,show ¬85≤k by omega]
private theorem added_point (U : Aligned F C E p) (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F C) (i : Fin W.row.walk.length) :
    combined U W (85+i.val)=point W p i := by simp [combined,i.isLt]

attribute [local irreducible] DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods Central.Classification.SeventeenCentral.SourceRods.rods

structure NetworkModel (w : Central.Classification.SeventeenCentral.SourceRods.Word) (v : Array Seam) where
  M : B17Unit22.VariableRadius.RadialBox.Model (network w v)
  radii : B17Unit22.VariableRadius.RadialBox.Feasible M (radiusCuts v)
  outer : ∀ e : DiskCovering.Exact.Root.IntegerDifferenceClosure.Edge, e∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank →
    1000000000*M.phase e.target-1000000000*M.phase e.source≤(e.weight:ℝ)

/-- All 151 original rods remain available alongside the two paid rods of each true handoff. -/
theorem model (U : Aligned F C E p) (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F C) (cap : r≤(Root.cap:ℝ)) :
    Nonempty (NetworkModel (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) (seams W p)):=by
  let w:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p
  let a:=seams W p
  let pts:=combined U W
  obtain ⟨u,wind⟩:=B17Unit22.ChordWalk.lift_of_gaps U.drawn.winds
  have anchor : B17Unit22.ChordWalk.Lift pts u:=⟨fun j=>(original_point U W _ (by have b:=Nat.mod_lt j (by decide : 0<17);omega)).trans (wind.point j),
    wind.gap,wind.period⟩
  have radius (i : Fin W.row.walk.length) :
      length (point W p i)=B17Unit22.SecondFrontier.boundary/Q:=(cut U W i).1
  have legs : ∀ e∈network w a,length (vsub (pts e.1) (pts e.2))≤(upperBound:ℝ):=by
    intro e mem
    apply le_trans _ (show r≤(upperBound:ℝ) from cap)
    rcases List.mem_append.mp mem with old|inner
    · obtain ⟨found,h⟩:=List.mem_filter.mp old
      obtain ⟨l,r⟩:=of_decide_eq_true h
      rw [show pts e.1=U.drawn.points e.1 from original_point U W _ l,
        show pts e.2=U.drawn.points e.2 from original_point U W _ r]
      have wire : e∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w) := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.mem_rods.mp found
      exact U.drawn.bounds e wire
    · obtain ⟨i,_,pair⟩:=List.mem_flatMap.mp inner
      have size : a.size=W.row.walk.length:=by simp [a,seams]
      let j:Fin W.row.walk.length:=⟨i.val,size ▸ i.isLt⟩
      have lookup : a[i.val]=(networkIndex C.pose p (W.row.walk.get j).a,networkIndex C.pose p (W.row.walk.get j).b):=by simp [a,seams,j ]
      rw [lookup] at pair
      have pay:=(cut U W j).2.2.2
      rcases List.mem_cons.mp pair with left|right
      · subst e
        change length (vsub (combined U W (85+j.val)) (combined U W (34+(networkIndex C.pose p (W.row.walk.get j).a).val)))≤r
        rw [added_point,original_point U W _ (by have z:=(networkIndex C.pose p (W.row.walk.get j).a).isLt;omega)]
        exact pay _ (by simp)
      · obtain rfl:=List.mem_singleton.mp right
        change length (vsub (combined U W (85+j.val)) (combined U W (34+(networkIndex C.pose p (W.row.walk.get j).b).val)))≤r
        rw [added_point,original_point U W _ (by have z:=(networkIndex C.pose p (W.row.walk.get j).b).isLt;omega)]
        exact pay _ (by simp)
  let Z : B17Unit22.VariableRadius.Original (network w a):=⟨pts,u,anchor,legs⟩
  have wall (j : Nat) : length (place Z j)≤Q:=by
    change length (vsmul Q (combined U W j))≤Q
    rw [similarity_length]
    have bound : length (combined U W j)≤1:=by
      unfold combined
      split
      next yes=>rw [radius];norm_num [B17Unit22.SecondFrontier.boundary,Q]
      next no=>have h:=U.drawn.disk j;nlinarith only [h,length_sq (U.drawn.points j),length_nonneg (U.drawn.points j),sq_nonneg (length (U.drawn.points j)-1)]
    nlinarith only [mul_nonneg (by norm_num : 0≤Q) (sub_nonneg.mpr bound)]
  let R : B17Unit22.VariableRadius.RadialBox.Model (network w a):=⟨Z,wall⟩
  have exactRadius : B17Unit22.VariableRadius.RadialBox.Feasible R (radiusCuts a):=by
    intro c mem
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
    let j:Fin W.row.walk.length:=⟨i.val,by simpa [a,seams] using i.isLt⟩
    change (B17Unit22.SecondMetric.outerRadius-2:ℚ)≤length (vsmul Q (combined U W (85+j.val))) ∧
      length (vsmul Q (combined U W (85+j.val)))≤(B17Unit22.SecondMetric.outerRadius-2:ℚ)
    rw [added_point,similarity_length,radius]
    norm_num [B17Unit22.SecondFrontier.boundary,outerRadius,Q]
  exact ⟨⟨R,exactRadius,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network_bound w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.verified wind cover.1 cap U.drawn.disk U.drawn.bounds⟩⟩

/-- The 17 lifted phases of the augmented network pay the original winding
test. The no-clique and short-walk prices refer to its same aligned drawing. -/
theorem geometry (U : Aligned F C E p) (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F C) (cap : r≤(Root.cap:ℝ)) :
    Geometry (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p):=by
  obtain ⟨R⟩:=model U W cap
  exact ⟨fun _=>no_clique U.layout _ _ _ _,
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.no_named U.drawn.winds cover.1 cap U.drawn.bounds,
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.closed_of_costs _ _ R.M.winding R.outer,
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.realized U.drawn.winds cover.1 cap U.drawn.disk U.drawn.bounds⟩

/-- No certified collection of directed angular differences around the actual
second-circle handoffs has a negative total on a balanced cycle. -/
def radialConsistent (w : Central.Classification.SeventeenCentral.SourceRods.Word) (v : Array Seam) : Prop :=
  ∀ (book : List B17Unit22.VariableRadius.RadialBox.Tariff) (cycle : List B17Unit22.VariableRadius.Edge),
    book.all B17Unit22.VariableRadius.RadialBox.good=true →
    B17Unit22.VariableRadius.RadialBox.check (radiusCuts v) book ⟨0,network w v,cycle⟩=false

theorem physical_radial (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (ok : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) {F : Frame D S} (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F C)
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) (agree : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) :
    radialConsistent (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) (seams W p) := by
  obtain ⟨U⟩:=original C M cap E ok p agree F
  obtain ⟨R⟩:=model U W cap
  intro book cycle verified
  apply Bool.eq_false_iff.mpr
  intro hit
  exact B17Unit22.VariableRadius.RadialBox.impossible (f:=⟨0,network (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) (seams W p),cycle⟩)
    R.M _ R.radii book verified hit

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Frontier
