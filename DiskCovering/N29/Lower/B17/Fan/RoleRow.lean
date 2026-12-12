module

public import DiskCovering.N29.Lower.B17.Fan.CornerGeometry
meta import DiskCovering.N29.Lower.B17.Fan.CornerGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
open Geometry.Basic (cross length length_sq sqDist_pos vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
  FanWords Exact.Interval FanScalar FanOrdinary ScalarTrigInterval FanArcs Geometry.Wheel.WheelTriangleGeometry

structure Tile where
  first : Nat
  last : Nat
  fee : Int
def apexTiles : Vector Tile 2048 := Vector.ofFn fun i =>
  let a := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.normBand i
  let z := support a
  ⟨DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.sqSlot (4*z.sLow^2),DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.sqSlot (4*z.sHigh^2),DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.numeratorAt (1/4) a⟩
def tilePass (a : Tile) (t : Leaf) (M : Int) :=
  a.last<DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.sqSlot (dLow t) ∨ DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.sqSlot (dHigh t)<a.first ∨ a.fee≤M
instance (a : Tile) (t : Leaf) (M : Int) : Decidable (tilePass a t M) := by
  unfold tilePass
  infer_instance
def checkTiles (tiles : Vector Tile 2048) (t : Leaf) (M : Int) :=
  (List.finRange 2048).all (fun i => decide (tilePass (tiles.get i) t M))
def pass (t : Leaf) (M : Int) := checkTiles apexTiles t M

private theorem tiles_pass_iff (tiles : Vector Tile 2048) (t : Leaf) (M : Int) :
    checkTiles tiles t M=true ↔ ∀ i : Fin 2048,tilePass (tiles.get i) t M := by
  unfold checkTiles
  constructor
  · intro h i
    exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  · intro h
    exact List.all_eq_true.mpr (fun i _ => decide_eq_true (h i))
def debit (t : Leaf) : Int := ⌈(unit:ℚ)*(1/5)*piBounds.hi*((t.hi:ℚ)/65536)⌉
def priced (t : Leaf) (M rate : Int) :=
  (decide (4<dLow t) || normalBad t) || (pass t M && decide (rate≤min (fareAt t t.lo) (fareAt t t.hi)-debit t-M))
def cellCheck (r s : Fin 128) (caps : Array Int) (rate : Int) : Bool :=
  let m := limit false r s
  (List.range (active m)).all fun k => priced (sample r s m k) (caps[k]?.getD 0) rate

theorem full_roles {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (o : outerRows w=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) {j : Nat} (jm : j∈DiskCovering.N29.Lower.B17.B17Unit22.TipChain.ordinary)
    (x y : Fin 128) (fees : Array Int) (rate : Int) (ok : cellCheck x y fees rate=true)
    (left : Contains (window x) (length (scaled d label (chord j).1)))
    (right : Contains (window y) (length (scaled d label (chord j).2))) :
    (rate:ℝ)≤(unit:ℝ)*entry w (scaled d label) j 1 1 := by
  let p := scaled d label
  let a := p (chord j).1
  let b := p (chord j).2
  let m := limit false x y
  have jo := List.mem_cons_of_mem 1 jm
  have noj : j≠1 := by intro eq;subst j;exact (by native_decide : 1∉DiskCovering.N29.Lower.B17.B17Unit22.TipChain.ordinary) jm
  have ring := from_original w freq L.covering cap H (Bool.and_eq_true_iff.mp o).1 real
  have turn : 0<cross a b := consecutive_cross ring L order H jo
  have zero : 0≤angle p j := by
    change 0≤Geometry.Basic.SignedAngle.value a b
    rw [Geometry.Basic.SignedAngle.value, ite_eq_left turn.le]
    exact (Geometry.Basic.VectorAngle.angle_mem_Icc a b).1
  obtain ⟨k,mem,lo,hi⟩ := angular_cell ring jo x y left right zero
  simp [noj] at mem lo hi
  let W := sample x y m k
  have nn : ∀ v : Fin 128,0≤(window v).lo := by native_decide
  have dom : Domain W a b := by
    refine ⟨min_le_min (by omega) le_rfl,(Nat.min_le_right _ _).trans (limit_range false x y).2,
      nn x,nn y,left,right,?_,?_⟩
    · change _≤angle p j
      simpa only [W,sample,m,phase,border,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using lo
    · change angle p j≤_
      simpa only [W,sample,m,phase,border,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hi
  have B := boxes dom
  obtain ⟨valid,faceEq⟩ := read_row o jo
  have chart := (rowFor w j).actual_chart L freq cap real valid
  obtain ⟨R,r0,r1,eq,iso⟩ := apex_bound chart
  let β := shellAngle w p j
  change sqDist a b=4*R^2*(Real.sin β)^2 at eq
  have tested : priced W (fees[k]?.getD 0) rate=true := List.all_eq_true.mp ok k (List.mem_range.mpr mem)
  rcases Bool.or_eq_true_iff.mp tested with dead | paid
  · rcases Bool.or_eq_true_iff.mp dead with diam | norm
    · have impossible : (4:ℝ)<dLow W := by exact_mod_cast of_decide_eq_true diam
      linarith only [diameter ⟨r0,r1⟩ eq,B.distLo,impossible]
    · obtain ⟨pw,fail⟩ := of_decide_eq_true norm
      have pf : (0:ℝ)<slack W := by exact_mod_cast pw
      have impossible : (4-(dLow W:ℝ))*(areaHi W:ℝ)^2<(slack W:ℝ)^2*(dLow W:ℝ) := by exact_mod_cast fail
      have law := frame_test (frame_of_word (Bool.and_eq_true_iff.mp o).1 L freq cap order H real j jm) rfl
          (show (0:ℝ)≤dLow W by dsimp [dLow];exact_mod_cast le_max_left (0:ℚ) _) B.distLo B.wedge B.gram
          (show (slack W:ℝ)=(q:ℝ)^2-1-(gramHi W:ℝ) by dsimp [slack];push_cast;rfl) pf
      exact (not_lt_of_ge law impossible).elim
  obtain ⟨covered,margin⟩ := Bool.and_eq_true_iff.mp paid
  have ne : a≠b := by intro e;rw [e] at turn;dsimp [cross] at turn;linarith
  let v := length (vsub a b)
  have vp : 0<v := Real.sqrt_pos.mpr (sqDist_pos ne)
  have d2 : v^2=sqDist a b := length_sq _
  have br : β∈Set.Ioo 0 Real.pi := apex_interior ne (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) eq
  have side : v=2*R*Real.sin β := (sq_eq_sq₀ vp.le (mul_nonneg (by linarith only [r0])
    (Real.sin_pos_of_pos_of_lt_pi br.1 br.2).le)).mp (by rw [d2,eq]; ring)
  obtain ⟨t,tile,cost⟩ := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.transferAt (1/4) (by norm_num) vp ⟨r0,r1⟩ br side
  have r := (tiles_pass_iff apexTiles W (fees[k]?.getD 0)).mp covered t
  unfold tilePass at r
  have lower := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.monotone_slot B.distLo
  have upper := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.monotone_slot B.distHi
  rw [DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.slot_cast] at lower upper
  rw [d2] at tile
  simp only [DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.slots,List.mem_range'_1] at tile
  have tileEq : apexTiles.get t =
      ⟨DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.sqSlot (4*(support (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.normBand t)).sLow^2),
        DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.sqSlot (4*(support (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.normBand t)).sHigh^2),
        DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.numeratorAt (1/4) (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.normBand t)⟩ := by
    unfold apexTiles
    exact Vector.getElem_ofFn t.isLt
  rw [tileEq] at r
  dsimp only at r
  have capi : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.numeratorAt (1/4) (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.normBand t)≤fees[k]?.getD 0 := by omega
  have money : (unit:ℝ)*(R^2*(Real.sin (2*β)/2+Real.sin β)+(1/4)*β)≤(fees[k]?.getD 0:ℝ) :=
    (by push_cast at cost;exact cost : _≤(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.numeratorAt (1/4) (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.normBand t):ℝ)).trans (by exact_mod_cast capi)
  have signed : face w p j≤triangleArea (p (rowFor w j).a) (p (rowFor w j).b) (p (rowFor w j).c) := by
    unfold face;rw [faceEq];exact (le_abs_self _).trans_eq (triangle_abs p _)
  change triangleArea _ _ _≤R^2*(Real.sin (2*β)/2+Real.sin β) at iso
  have faceCost := mul_le_mul_of_nonneg_left (signed.trans iso) (by norm_num [unit] : 0≤(unit:ℝ))
  have phase : angle p j≤(piBounds.hi:ℝ)*((W.hi:ℝ)/65536) :=
    dom.phaseHi.trans (mul_le_mul_of_nonneg_right pi_contains.2 (by positivity))
  have deb : (unit:ℝ)*(1/5)*(angle p j)≤(debit W:ℝ) := by
    have ratePos : (0:ℝ)≤(unit:ℝ)*(1/5) := by norm_num [unit]
    calc _≤(unit:ℝ)*(1/5)*((piBounds.hi:ℝ)*((W.hi:ℝ)/65536)) := mul_le_mul_of_nonneg_left phase ratePos
         _=(unit:ℝ)*(1/5)*(piBounds.hi:ℝ)*((W.hi:ℝ)/65536) := by ring
         _≤_ := by
           have h := (Rat.cast_le_intCast (K:=ℝ)).mpr (Int.le_ceil ((unit:ℚ)*(1/5)*piBounds.hi*((W.hi:ℚ)/65536)))
           push_cast at h
           exact h
  have rate' : (rate:ℝ)≤(min (fareAt W W.lo) (fareAt W W.hi):ℝ)-(debit W:ℝ)-(fees[k]?.getD 0:ℝ) := by exact_mod_cast (of_decide_eq_true margin)
  have id := price_identity o L freq cap order H real jo (1:ℝ) 1
  norm_num [effective,eta] at id
  change entry w p j 1 1=
    length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(1/4:ℝ))*angle p j-
      (face w p j+(1/4:ℝ)*β) at id
  have total := B.cost
  change _≤(unit:ℝ)*(length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(eta:ℝ))*angle p j) at total
  have feesBound : (unit:ℝ)*(face w p j+(1/4:ℝ)*β)≤(fees[k]?.getD 0:ℝ) := by
    linarith only [money,faceCost]
  norm_num [effective,eta] at total
  rw [id]
  rcases total with lo | hi
  · have low := (min_le_left _ (↑(fareAt W W.hi):ℝ)).trans lo
    linarith only [rate',deb,low,feesBound]
  · have high := (min_le_right (↑(fareAt W W.lo):ℝ) _).trans hi
    linarith only [rate',deb,high,feesBound]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
