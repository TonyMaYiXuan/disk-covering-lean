module

public import DiskCovering.N29.Lower.B17.Fan.ScalarData
meta import DiskCovering.N29.Lower.B17.Fan.ScalarData

@[expose] public section

/-! Actual disk-8 local price inequalities on all real angle triples in
the full simplex. The common radius parameter is handled at 0 and 1. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar
open DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.Classification Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi

def low (p : Payment) := min (coeffA p).d (min (coeffB p).d (coeffC p).d)
def fullBand : Band := ⟨0,1⟩
def checksAt (depth : Nat) (p : Payment) : Bool := decide (p.da≤0 ∧ p.db≤0 ∧ p.dc≤0 ∧ low p≤0 ∧
    -(low p)*piBounds.hi≤p.cap+1/250) && walk samples p depth fullBand fullBand

def checks := checksAt 7

theorem trig_checked : validData samples=true := by native_decide
theorem caps_checked : rows.all checks=true := by native_decide

private theorem unit_bound {depth : Nat} (p : Payment) (okRow : checksAt depth p=true) {a b c:ℝ} (ha : a∈Set.Icc (0:ℝ) Real.pi)
    (hb : b∈Set.Icc (0:ℝ) Real.pi) (hc : c∈Set.Icc (0:ℝ) Real.pi) (sum : a+b+c=Real.pi) :
    val (coeffA p) a+val (coeffB p) b+val (coeffC p) c≤(p.cap:ℝ)+1/250 := by
  have h := (Bool.and_eq_true_iff.mp okRow).2
  have domain {t:ℝ} (bound : t∈Set.Icc (0:ℝ) Real.pi) : fullBand.has (t/Real.pi) :=
    ⟨by simpa [fullBand] using div_nonneg bound.1 Real.pi_pos.le,by simpa [fullBand] using (div_le_one Real.pi_pos).mpr bound.2⟩
  have lap : a/Real.pi+b/Real.pi+c/Real.pi=1 := by rw [←add_div,←add_div,sum,div_self Real.pi_ne_zero]
  have endpt := walk_bound trig_checked h (domain ha) (domain hb) (div_nonneg hc.1 Real.pi_pos.le) lap
  have cancel (t : ℝ) : Real.pi*(t/Real.pi)=t := by field_simp
  simpa only [cancel] using endpt

private theorem zero_bound {depth : Nat} (p : Payment) (okRow : checksAt depth p=true) {a b c:ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (sum : a+b+c=Real.pi) :
    -((coeffA p).d:ℝ)*a-((coeffB p).d:ℝ)*b-((coeffC p).d:ℝ)*c≤(p.cap:ℝ)+1/250 := by
  obtain ⟨_,_,_,sign,ok⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp okRow).1
  have A : (low p:ℝ)≤(coeffA p).d := by exact_mod_cast min_le_left (coeffA p).d (min (coeffB p).d (coeffC p).d)
  have B : (low p:ℝ)≤(coeffB p).d := by exact_mod_cast (min_le_right _ _).trans (min_le_left (coeffB p).d (coeffC p).d)
  have C : (low p:ℝ)≤(coeffC p).d := by exact_mod_cast (min_le_right _ _).trans (min_le_right (coeffB p).d (coeffC p).d)
  have dg : (low p:ℝ)≤0 := by exact_mod_cast sign
  have U := mul_le_mul_of_nonneg_left pi_contains.2 (neg_nonneg.mpr dg)
  have bound : -(low p:ℝ)*(piBounds.hi:ℝ)≤(p.cap:ℝ)+1/250 := by
    have h := Rat.cast_le (K:=ℝ).mpr ok
    push_cast at h
    norm_num at h ⊢
    exact h
  have eq := congrArg (fun x : ℝ => (low p:ℝ)*x) sum
  linarith only [mul_le_mul_of_nonneg_right A ha,mul_le_mul_of_nonneg_right B hb,mul_le_mul_of_nonneg_right C hc,U,bound,eq]

private theorem distance (p : Nat→Point) (a b : Nat) : sqDist (p (undirected a b).1) (p (undirected a b).2)=sqDist (p a) (p b) := by
  rcases le_total a b with h | h
  · simp [undirected,min_eq_left h,max_eq_right h]
  · simp [undirected,min_eq_right h,max_eq_left h,sqDist];ring 

theorem original_score_form {depth : Nat} (p : Nat→Point) (u : Payment) (okRow : checksAt depth u=true) :
    localScore p u=area p u+((coeffA u).w:ℝ)*sqDist (p u.b) (p u.c)+
      ((coeffB u).w:ℝ)*sqDist (p u.c) (p u.a)+((coeffC u).w:ℝ)*sqDist (p u.a) (p u.b)-
      ((coeffA u).d:ℝ)*corner (p u.a) (p u.b) (p u.c)-((coeffB u).d:ℝ)*corner (p u.b) (p u.c) (p u.a)-
      ((coeffC u).d:ℝ)*corner (p u.c) (p u.a) (p u.b) := by
  let charge (e : FEdge) := sqDist (p e.1) (p e.2)
  have balance (ls : List (FEdge × Int)) :
      ((ls.filterMap (fun (e,z) => if 0<z then some (e,z.natAbs) else none)).map (rod p)).sum-
      ((ls.filterMap (fun (e,z) => if z<0 then some (e,z.natAbs) else none)).map (rod p)).sum=
      (ls.map (fun (e,z) => (z:ℝ)*charge e)).sum := by
    induction ls with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨e,z⟩ := x
      cases z with
      | ofNat k =>
        cases k with
        | zero => simpa [List.filterMap_cons] using ih
        | succ k =>
          have nn : ¬(↑(k+1):ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg _)
          have pos : 0 < (↑(k+1):ℤ) := Int.natCast_pos.mpr (Nat.succ_pos _)
          simp only [Int.ofNat_eq_natCast,List.filterMap_cons,ite_eq_left pos,ite_eq_right nn,
            List.map_cons,List.sum_cons,rod,charge,Int.natAbs_natCast,Int.cast_natCast] at ih ⊢
          linarith only [ih]
      | negSucc k =>
        have nn : ¬0 < Int.negSucc k := by omega
        have neg : Int.negSucc k < 0 := by omega
        simp only [List.filterMap_cons,ite_eq_left neg,ite_eq_right nn,List.map_cons,List.sum_cons,
          rod,charge,Int.natAbs_negSucc,Int.cast_negSucc,Nat.cast_succ] at ih ⊢
        linarith only [ih]
  have neg (ls : List (Key × Int)) (non : ∀ z∈ls,z.2≤0) :
      ((ls.filterMap (fun (x,z) => if z<0 then some (x,z.natAbs) else none)).map (deepAngle p)).sum=
      -(ls.map (fun (x,z) => (z:ℝ)*amt p x)).sum := by
    induction ls with
    | nil => simp
    | cons h xs ih =>
      obtain ⟨a,z⟩ := h
      have pr : z≤0 := non (a,z) (List.mem_cons_self ..)
      have tail := ih (fun t ht => non t (by simp [ht]))
      cases z with
      | ofNat k =>
        have eq : k=0 := by
          change (↑k:ℤ) ≤ 0 at pr
          exact Nat.eq_zero_of_le_zero (Int.ofNat_le.mp pr)
        subst k; simpa [List.filterMap_cons] using tail
      | negSucc k =>
        simp only [List.filterMap_cons,ite_eq_left (Int.negSucc_lt_zero k),List.map_cons,
          List.sum_cons,deepAngle,Int.natAbs_negSucc,Int.cast_negSucc,Nat.cast_succ] at tail ⊢
        linarith only [tail]
  obtain ⟨ha,hb,hc,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp okRow).1
  have rates : ∀ z∈u.keys.zip [u.da,u.db,u.dc],z.2≤0 := by
    intro z mem
    simp only [FanCentral.Payment.keys,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> assumption
  unfold localScore posTerms negTerms FanCentral.Payment.deep
  rw [balance,neg _ rates]
  dsimp only [FanCentral.Payment.rodTerms,charge,FanCentral.Payment.keys,coeffA,coeffB,coeffC]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.zip_cons_cons,List.zip_nil_left,
    List.map_cons,List.map_nil,distance,key_amount]
  by_cases seam : u.id<27 <;> simp [FanCentral.Payment.seam,seam,key_amount] <;> ring

theorem charged_at {depth : Nat} (p : Nat→Point) (s : Payment) (okRow : checksAt depth s=true) (chart : Chart (p s.a) (p s.b) (p s.c)) :
    localScore p s≤(s.cap:ℝ)+1/250 := by
  obtain ⟨sum,R,r0,r1,A,B,C,ar⟩ := chart
  let a := corner (p s.a) (p s.b) (p s.c)
  let b := corner (p s.b) (p s.c) (p s.a)
  let c := corner (p s.c) (p s.a) (p s.b)
  let top := val (coeffA s) a+val (coeffB s) b+val (coeffC s) c
  let bottom := -((coeffA s).d:ℝ)*a-((coeffB s).d:ℝ)*b-((coeffC s).d:ℝ)*c
  have pos (x y z : Point) : corner x y z∈Set.Icc (0:ℝ) Real.pi := Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have upper : top≤(s.cap:ℝ)+1/250 := unit_bound s okRow (pos _ _ _) (pos _ _ _) (pos _ _ _) sum
  have zero : bottom≤(s.cap:ℝ)+1/250 := zero_bound s okRow (pos _ _ _).1 (pos _ _ _).1 (pos _ _ _).1 sum
  have trig (x : ℝ) : 2*(1-Real.cos (2*x))=4*(Real.sin x)^2 := by
    rw [Real.cos_two_mul];linarith only [Real.sin_sq_add_cos_sq x]
  have eq : localScore p s=R^2*top+(1-R^2)*bottom := by
    rw [original_score_form p s okRow,area,A,B,C,ar]
    dsimp only [top,bottom,a,b,c,val,coeffA,coeffB,coeffC]
    simp only [Rat.cast_zero,zero_mul,add_zero]
    push_cast
    have A' := trig (corner (p s.a) (p s.b) (p s.c))
    have B' := trig (corner (p s.b) (p s.c) (p s.a))
    have C' := trig (corner (p s.c) (p s.a) (p s.b))
    linear_combination -R^2*((s.wa:ℝ)/100000)*A' -R^2*((s.wb:ℝ)/100000)*B' -R^2*((s.wc:ℝ)/100000)*C'
  rw [eq]
  have rcap : 0≤1-R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr r1) (by linarith only [r0] : 0≤1+R)]
  linarith only [mul_le_mul_of_nonneg_left upper (sq_nonneg R),mul_le_mul_of_nonneg_left zero rcap]

theorem charged_checked (p : Nat→Point) (s : Payment) (okRow : checks s=true)
    (chart : Chart (p s.a) (p s.b) (p s.c)) : localScore p s≤(s.cap:ℝ)+1/250 :=
  charged_at p s okRow chart

theorem charged_chart (p : Nat→Point) (s : Payment) (mem : s∈rows) (chart : Chart (p s.a) (p s.b) (p s.c)) :
    localScore p s≤(s.cap:ℝ)+1/250 :=
  charged_checked p s (List.all_eq_true.mp caps_checked s mem) chart

theorem actual_central {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (real : ∀ j : Fin 39, labelledTriangle label (fs word j.val) ∈ K.1) :
    DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.interior word (scaled d label)<(upper:ℝ)+881/10000 :=
  from_local L freq cap real (fun q h => charged_chart _ q h (q.actual_chart L freq cap real (original_rows.1 q h)))

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar
