module

public import DiskCovering.N29.Lower.B16.K10.DiskPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (cross length)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes boundary rim cancel integral edgeValue cancel_sum triangle_bill)
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast
open scoped BigOperators Classical
noncomputable section

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell → Fin n} {hb : (positiveOwners d).card=16}
variable {row : Row} {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {f : Bool} {a : Shell}

private theorem areas_mirror (p : Site → Point) (ts : List Tri) :
    areas (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true ∘ p) ts = -(areas p ts) := by
  have edge (e : B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Edge 26) :
      edgeValue (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true ∘ p) e = -edgeValue p e := by
    dsimp [edgeValue,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,cross];ring
  have mirrorSum (es : List (B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Edge 26)) :
      integral (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true ∘ p) es = -(integral p es) := by
    induction es with
    | nil => simp [integral]
    | cons e es ih =>
      change edgeValue (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true ∘ p) e + integral (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true ∘ p) es =
        -(edgeValue p e + integral p es)
      rw [edge,ih];ring
  exact mirrorSum _

private theorem fee (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (ts : List Tri) (seen : ∀ t∈ts, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Owns W.g ((nodes t).image
      (fromSite (pose x f a) (shift W.g (pose x f a 0) (flip x f)) (flip x f)))) :
    |areas (Z.z ∘ node) ts| ≤ (ts.length:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  let sh := pose x f a
  let b := flip x f
  let base := shift W.g (sh 0) b
  have atNode (i : Site) : Z.z (node i) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.location W.drawing (fromSite sh base b i)) := by
    by_cases h : i.val < 10
    · simp [node,fromSite,h,Z.shellAt,sh,b]
    · simp [node,fromSite,h,Z.ownerAt,base,sh,b]
  have common (t : Tri) (ht : t ∈ ts) : ∃ w,∀ i ∈ nodes t,sqDist ((Z.z∘node) i) w ≤ r^2 := by
    obtain ⟨q,hq⟩ := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.actual_row W.drawing (seen t ht)
    exact ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b q,fun i hi => by rw [Function.comp_apply,atNode,dist_orient];exact hq _ (Finset.mem_image_of_mem _ hi)⟩
  have upper := triangle_bill (Z.z ∘ node) ts common
  have lower := triangle_bill (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true ∘ (Z.z ∘ node)) ts (by
    intro t ht;obtain ⟨p,hp⟩ := common t ht
    exact ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true p,fun i hi => by rw [Function.comp_apply,dist_orient];exact hp i hi⟩)
  change areas (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true ∘ (Z.z ∘ node)) ts ≤ _ at lower
  rw [areas_mirror] at lower
  exact abs_le.mpr ⟨by linarith only [lower],upper⟩

private theorem area_append (p : Site → Point) (a b : List Tri) : areas p (a++b) = areas p a + areas p b := by
  simp [areas,integral]

private theorem stokes (z : Node → Point) (w : List Nat) (closed : cancel (boundaryChain w) [] = []) :
    poly (z∘owner)-areas (z∘node) (outerTriangles w) =
    poly (z∘shell)+areas (z∘node) (innerTriangles w) := by
  let p := z ∘ node
  have add (a b) : integral p (a++b)=integral p a+integral p b := by simp [integral]
  have rev : integral p (rim (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=10)) true) = -poly (z∘owner) := by
    rw [B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary_value]
    simp [B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon,poly,p,Finset.sum_div,Function.comp_def,node_owner]
  have pos : integral p (rim (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (k:=10)) false) = poly (z∘shell) := by
    rw [polygon_value];simp [poly,p,Function.comp_def,node_shell]
  have eq := cancel_sum p (boundaryChain w) []
  rw [closed,boundaryChain,add,add,add,pos,rev] at eq
  change 0 = (areas p (outerTriangles w) + areas p (innerTriangles w) + poly (z∘shell) + -poly (z∘owner)) + 0 at eq
  linarith only [eq]

theorem area_paid (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (M : CappedMinimum 29 n r d)
    (cap : r ≤ (Root.cap:ℝ)) (auto : Autonomous d mark r D.labels Q)
    (none : ∀ t∈D.labels.1, ¬t⊆positiveOwners d) (count : (onBlock D.labels.1 Q).card ≤ 14)
    (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (chart : areaStamp W.g x f a row.word) (G : Group) (known : isArea row.word G = true) :
    eval Z.z G.terms ≤ (G.cap:ℝ)*r^2 := by
  let w := wholeWord W.g x f a
  let o := outerTriangles w
  let s := innerTriangles w
  let p := Z.z ∘ node
  let B : ℝ := (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  obtain ⟨sum16,len10,k16,k10,op,sp,named,closed,seen⟩ := chart
  have bore := outer_bounds W Z A Y M cap auto none w sum16 named
  have sh := shell_cap W Z M count identity
  have chain := stokes Z.z w closed
  have so (t : Tri) (ht : t∈o) := seen t (List.mem_append_left _ ht)
  have ss (t : Tri) (ht : t∈s) := seen t (List.mem_append_right _ ht)
  have lo : o.length = 16 := by simpa [o,outerTriangles] using sum16
  have ls : s.length = 10 := by simpa [s,innerTriangles] using len10
  have ol : ((o.drop row.word.sum).length:ℝ)=16-(row.word.sum:ℝ) := by
    simp only [List.length_drop,lo,Nat.cast_sub k16,Nat.cast_ofNat]
  have sl : ((s.drop row.word.length).length:ℝ)=10-(row.word.length:ℝ) := by
    simp only [List.length_drop,ls,Nat.cast_sub k10,Nat.cast_ofNat]
  have si : ((s.take row.word.length).length:ℝ) = (row.word.length:ℝ) := by simp [ls,Nat.min_eq_left k10]
  have fullS := (abs_le.mp (fee W Z s ss)).2
  have remainderO := abs_le.mp (fee W Z (o.drop row.word.sum) (fun t h => so t (List.mem_of_mem_drop h)))
  have remainderS := (abs_le.mp (fee W Z (s.drop row.word.length) (fun t h => ss t (List.mem_of_mem_drop h)))).2
  have earlyS := (abs_le.mp (fee W Z (s.take row.word.length) (fun t h => ss t (List.mem_of_mem_take h)))).2
  rw [ls] at fullS
  rw [sl] at remainderS
  rw [ol] at remainderO
  rw [si,sp] at earlyS
  have ao : areas p o = areas p (outerTriangles row.word) + areas p (o.drop row.word.sum) := by
    rw [←op,←area_append,List.take_append_drop]
  have ai : areas p s = areas p (innerTriangles row.word) + areas p (s.drop row.word.length) := by
    rw [←sp,←area_append,List.take_append_drop]
  obtain ⟨tag,_,priceTest⟩ := List.any_eq_true.mp known
  obtain ⟨body,price⟩ := of_decide_eq_true priceTest
  have cp : (areaRate row.word tag:ℝ) ≤ (G.cap:ℝ) := by exact_mod_cast price
  apply le_trans _ (mul_le_mul_of_nonneg_right cp (sq_nonneg r))
  rw [body,area_values]
  have kmax : (row.word.length:ℝ) ≤ 10 := by exact_mod_cast k10
  have charge : 0 ≤ B := mul_nonneg (by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]) (sq_nonneg r)
  have smallS := mul_le_mul_of_nonneg_right kmax charge
  have smallO : 0 ≤ (row.word.sum:ℝ)*B := mul_nonneg (by positivity) charge
  have compare16 : 16*B ≤ (137/5)*r^2 := by
    dsimp only [B];rw [←mul_assoc];apply mul_le_mul_of_nonneg_right _ (sq_nonneg r); norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  change poly (Z.z∘owner) ≤ _ ∧ (137/5)*r^2 ≤ poly (Z.z∘owner)-areas p o ∧
    poly (Z.z∘owner)-areas p o ≤ _ at bore
  change poly (Z.z∘owner)-areas p o = poly (Z.z∘shell)+areas p s at chain
  change areas p s ≤ 10*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 at fullS
  fin_cases tag <;> norm_num [areaRate, Matrix.cons_val,
    Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_natCast,Rat.cast_zero,zero_mul]
  on_goal 4 => rw [← show (row.word.sum:ℝ)=(List.map (Rat.cast ∘ Nat.cast) row.word).sum by
    calc
      (row.word.sum:ℝ) = ((row.word.sum:ℚ):ℝ) := by rw [Rat.cast_natCast]
      _ = _ := by rw [Nat.cast_list_sum (R:=ℚ),Rat.cast_list_sum,List.map_map]]
  all_goals dsimp only [B] at charge smallO smallS compare16
  all_goals linarith only [bore.1,bore.2.1,bore.2.2,sh,chain,fullS,ao,ai,remainderO.1,remainderO.2,remainderS,earlyS,smallS,smallO,compare16,charge]

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped Classical

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell → Fin n} {hb : (positiveOwners d).card=16}

theorem outer_excluded (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A)
    (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (M : CappedMinimum 29 n r d)
    (coarse : 10/49 ≤ r) (cap : r ≤ (Root.cap:ℝ)) (auto : Autonomous d mark r D.labels Q)
    (none : ∀ t∈D.labels.1, ¬t⊆positiveOwners d) (count : (onBlock D.labels.1 Q).card ≤ 14)
    (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) (f : Bool) (a : Shell) (actual : W.g = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a)
    {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {row : Row} (loc : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i = some x) (read : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x = some row)
    (outer : row.kind < 2) : False := by
  have bill := charts i
  simp only [test,loc,read,ite_eq_left outer,Bool.and_eq_true_iff,decide_eq_true_eq] at bill
  have geom := area_charts i
  simp only [testArea,loc,read,ite_eq_left outer,Bool.and_eq_true_iff,decide_eq_true_eq] at geom
  have c : chartOK W.g x f a row.word = true := by rw [actual]; exact bill.2 f a
  have chart : areaStamp W.g x f a row.word := by rw [actual]; exact geom.2 f a
  obtain ⟨z⟩ := realize W.drawing row x f a bill.1 c
  apply reject_other_groups W z M cap read
  intro t mem unradial
  have testFee := List.all_eq_true.mp geom.1 t mem
  change (isRadial t.1 || isAffine row.word t.1 || isArea row.word t.1) = true at testFee
  rw [unradial] at testFee
  cases h : isAffine row.word t.1 with
  | true => exact affine_paid W z A Y auto M coarse cap none t.1 h
  | false =>
    have area : isArea row.word t.1 = true := by simpa [h] using testFee
    exact area_paid W z A Y M cap auto none count identity chart t.1 area

/-- Of the 356 genuinely active original exteriors, only the nine central-area
rows and the forty threshold rows remain after charging every pure annular row. -/
theorem central_only (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A)
    (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (M : CappedMinimum 29 n r d)
    (coarse : 10/49 ≤ r) (cap : r ≤ (Root.cap:ℝ)) (auto : Autonomous d mark r D.labels Q)
    (none : ∀ t∈D.labels.1, ¬t⊆positiveOwners d) (count : (onBlock D.labels.1 Q).card ≤ 14)
    (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (active : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Active W.g rfl) :
    ∃ (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (row : Row) (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) (f : Bool) (a : Shell),
      DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i = some x ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x = some row ∧ (row.kind = 2 ∨ row.kind = 3) ∧
      W.g = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.prefixFits (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) x row := by
  obtain ⟨⟨i,f,a⟩,live,measured⟩ := active
  have actual : W.g = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a := funext measured
  have good := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.complete i
  rw [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.test,ite_eq_left live] at good
  cases h : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => simp [h] at good
  | some x =>
    cases hr : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => simp [h,hr] at good
    | some row =>
      have rules : row.kind < 4 ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.prefixFits (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) x row := by simpa [h,hr] using good
      have finish := outer_excluded A Y W M coarse cap auto none count identity i f a actual h hr
      have lower : 2≤row.kind := Nat.le_of_not_gt finish
      have upper : row.kind<4 := rules.1
      exact ⟨x,row,i,f,a,h,hr,by omega,actual,rules.2⟩

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
