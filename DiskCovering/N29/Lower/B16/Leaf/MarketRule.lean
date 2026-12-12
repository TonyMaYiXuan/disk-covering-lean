module

public import DiskCovering.N29.Lower.B16.Leaf.Endpoint
public import DiskCovering.N29.Lower.B16.Leaf.TurnWindow
public import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
open Geometry.Basic (length length_sq length_vsub_swap length_vsub_triangle vsub)
open Geometry.Rod (orient)
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.AnnularPrice B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice.Band B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCapTree
open B17.Bridge.Classification.SeventeenBridgeCorner (Metric omega)
open scoped Classical
structure Jump (g : Bool) (P A Z B : Point) (t : ℝ) : Prop where
  metric : Metric P A Z B
  pos : 0<length (vsub A B)
  turn0 : 0≤t
  turnπ : t≤Real.pi
  foot : t≤beta B18.Classification.Eighteen.Chord.q (length A)+beta B18.Classification.Eighteen.Chord.q (length B)+(extra g:ℝ)
  chord : (length (vsub A B))^2=(length A-length B)^2+4*length A*length B*(Real.sin (t/2))^2
  three : g=true → 9<sqDist A B
  front : g=false → sqDist A B≤25/4 → omega P A Z B≤Real.pi

theorem foot_scale : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)=(B18.Classification.Eighteen.Chord.q:ℝ) :=
  congrArg (fun q : ℚ => (q:ℝ)) (by decide +kernel : DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q=B18.Classification.Eighteen.Chord.q)

theorem test_sound {g : Bool} {P A Z B : Point} {t : ℝ} (H : Jump g P A Z B t) {V W T : Bounds} {fee : ℚ}
    (sv : Contains V (length A)) (sw : Contains W (length B)) (st : Contains T t)
    (ok : test g fee V W T=true) :
    (fee:ℝ)≤length A*length B*Real.sin t/2-(slope g:ℝ)*t-(orient P A B/2+(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g:ℝ)*omega P A Z B) := by
  obtain ⟨guard,result⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨v0,w0,t0,t1⟩:=of_decide_eq_true guard
  have band:=chord_range H.turn0 H.turnπ H.chord sv sw st v0 w0 t0 t1
  have eq : (length (vsub A B))^2=sqDist A B := length_sq _
  rw [eq] at band
  have sector:=sector_bound (c:=rule g fee) sv sw st v0 w0 H.turn0 H.turnπ t1
  have M:=H.metric
  have la:=M.leftRod;have lb:=M.rightRod
  have triangle : length (vsub A B)≤length (vsub A P)+length (vsub B P) := by simpa only [length_vsub_swap P B] using length_vsub_triangle A P B
  have top:=pow_le_pow_left₀ H.pos.le (show length (vsub A B)≤4 by linarith only [la,lb,triangle]) 2
  rw [eq] at top
  have nonnegative : 0≤sqDist A B := by unfold sqDist; positivity
  rcases Bool.or_eq_true_iff.mp result with rejected|paid
  · rcases Bool.or_eq_true_iff.mp rejected with feet|cut
    · obtain ⟨rows,cut⟩:=Bool.and_eq_true_iff.mp feet
      obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp rows
      have l:=(angleRow V B18.Classification.Eighteen.Chord.q).sound a sv
      have r:=(angleRow W B18.Classification.Eighteen.Chord.q).sound b sw
      have z : ((angleRow V B18.Classification.Eighteen.Chord.q).upper:ℝ)+((angleRow W B18.Classification.Eighteen.Chord.q).upper:ℝ)+(extra g:ℝ)<(T.lo:ℝ) := by exact_mod_cast of_decide_eq_true cut
      have foot := H.foot
      rw [foot_scale] at l r
      linarith only [z,st.1,foot,l,r]
    · rcases of_decide_eq_true cut with long|⟨g3,lo⟩
      · have l : (16:ℝ)<zl V W T := by exact_mod_cast long
        norm_num at top;linarith only [l,band.1,top]
      · have l : (zu V W T:ℝ)≤9 := by exact_mod_cast lo
        linarith only [l,band.2,H.three g3]
  · let b:=jumpBand g V W T
    let room:=base (rule g fee) V W T-fee
    have left : (lowerSq g V W T:ℝ)≤sqDist A B := by
      cases g
      · simp only [lowerSq,Bool.false_eq_true,ite_false,Rat.cast_max,Rat.cast_zero,max_le_iff]
        exact ⟨nonnegative,band.1⟩
      · simp only [lowerSq,ite_true,Rat.cast_max,Rat.cast_ofNat,max_le_iff]
        exact ⟨(H.three rfl).le,band.1⟩
    have hit : (4*loSq b:ℚ)≤sqDist A B ∧ sqDist A B≤(4*hiSq b:ℚ) := by
      dsimp [b,jumpBand,propose];push_cast
      constructor
      · rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤4),mul_zero,max_le_iff]
        constructor <;> linarith only [left,nonnegative]
      · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤4),le_min_iff]
        constructor <;> nlinarith only [top,band.2]
    have k0 : 0≤DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g := by cases g <;> norm_num [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate]
    have cap : orient P A B/2+(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g:ℝ)*omega P A Z B≤(room:ℝ) := by
      unfold jumpPay at paid
      split at paid
      · rename_i yes
        obtain ⟨flag,size⟩:=Bool.and_eq_true_iff.mp yes
        have not3 : g=false := by cases g <;> simp_all
        have hiQ : zu V W T≤(25/4:ℚ) := of_decide_eq_true size
        have hi := (Rat.cast_le (K:=ℝ)).mpr hiQ
        push_cast at hi
        obtain ⟨ok,pass⟩:=Bool.and_eq_true_iff.mp paid
        have a:=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Endpoint.front_sound M k0 b ok H.pos (H.front not3 (band.2.trans hi)) hit
        exact a.trans (by exact_mod_cast of_decide_eq_true pass)
      · exact B17.Bridge.Classification.SeventeenBridgeCorner.Price.bin_sound M b paid hit
    dsimp [rule,room] at sector cap;push_cast at cap
    linarith only [sector,cap]

theorem run_sound {g : Bool} {P A Z B : Point} {t : ℝ} (H : Jump g P A Z B t) (k:ℕ) {V W T : Bounds} {fee : ℚ}
    (sv : Contains V (length A)) (sw : Contains W (length B)) (st : Contains T t) (ck : run g fee V W T k=true) :
    (fee:ℝ)≤length A*length B*Real.sin t/2-(slope g:ℝ)*t-(orient P A B/2+(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g:ℝ)*omega P A Z B) := by
  induction k generalizing V W T with
  | zero => exact test_sound H sv sw st ck
  | succ k ih =>
    rw [run,Bool.or_eq_true_iff] at ck
    rcases ck with good|both
    · exact test_sound H sv sw st good
    split at both
    · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
      exact (midpoint_cases st).elim (fun h=>ih sv sw h l) (fun h=>ih sv sw h r)
    · split at both
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
        exact (midpoint_cases sv).elim (fun h=>ih h sw st l) (fun h=>ih h sw st r)
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
        exact (midpoint_cases sw).elim (fun h=>ih sv h st l) (fun h=>ih sv h st r)
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
