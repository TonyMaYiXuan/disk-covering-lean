module

public import DiskCovering.N29.Lower.B17.Valence.ReuseExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend
open DiskCovering.N29.Lower.B17.B17Unit22 (words)
open Geometry.Basic (blend)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanCentral Fan.B17Unit22.FanScalar Fan.B17Unit22.FanLedger Fan.B17Unit22.FanWords Classification.B17Unit22.FanTriangle Exact.Interval.ScalarTrigInterval
open DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample

def qr (μ : Nat→Int) (j : Nat) : ℚ := (μ j:ℚ)/100000
def diff (μ : Nat→Int) (b : ℚ) (j : Nat) := b*qr atNode j-qr μ j
def toll (μ : Nat→Int) (b : ℚ) (s : Payment) := max (diff μ b s.a) (max (diff μ b s.b) (diff μ b s.c))
def piUp (t : ℚ) := t * (if 0≤t then piBounds.hi else piBounds.lo)
def line (μ : Nat→Int) (b : ℚ) (s : Payment) :=
  (1-b)*(s.cap+1/1000)+b*upperFace atNode s (radiusCap s)+piUp (toll μ b s)
theorem turn_up (w : ℚ) : (w:ℝ)*Real.pi≤(piUp w:ℝ) := by
  by_cases h : 0≤w
  · simpa [piUp,h] using mul_le_mul_of_nonneg_left pi_contains.2 (show 0≤(w:ℝ) by exact_mod_cast h)
  · simpa [piUp,h] using mul_le_mul_of_nonpos_left pi_contains.1 (show (w:ℝ)≤0 by exact_mod_cast le_of_not_ge h)

theorem pay (μ : Nat→Int) (b : ℚ) (p : Nat→Point) (s : Payment)
    (coef : 0≤b ∧ b≤1) (geometry : Chart (p s.a) (p s.b) (p s.c))
    (raw : localScore p s≤(s.cap:ℝ)+1/1000) (base : centerCost (rate atNode) p s≤(upperFace atNode s (radiusCap s):ℝ)) :
    centerCost (rate μ) p s≤(line μ b s:ℝ) := by
  let A := corner (p s.a) (p s.b) (p s.c)
  let B := corner (p s.b) (p s.c) (p s.a)
  let C := corner (p s.c) (p s.a) (p s.b)
  have total : A+B+C=Real.pi := geometry.1
  let v := toll μ b s
  have bound (j : Nat) (h : diff μ b j≤v) (x : ℝ) (h0 : 0≤x) :
      ((b:ℝ)*rate atNode j-rate μ j)*x≤(v:ℝ)*x := by
    have z : (diff μ b j:ℝ)≤(v:ℝ) := by exact_mod_cast h
    unfold diff qr at z
    push_cast at z
    simpa only [rate] using mul_le_mul_of_nonneg_right z h0
  have x := bound s.a (le_max_left _ _) A (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have y := bound s.b ((le_max_left _ _).trans (le_max_right _ _)) B (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have z := bound s.c ((le_max_right _ _).trans (le_max_right _ _)) C (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have c0 : 0≤(b:ℝ) := by exact_mod_cast coef.1
  have c1 : 0≤1-(b:ℝ) := sub_nonneg.mpr (by exact_mod_cast coef.2)
  have one := mul_le_mul_of_nonneg_left raw c1
  have two := mul_le_mul_of_nonneg_left base c0
  have both := turn_up v
  have exactAngle := congrArg (fun x : ℝ=>(v:ℝ)*x) total
  have form (ν : Nat→Int) : centerCost (rate ν) p s =
      localScore p s-rate ν s.a*A-rate ν s.b*B-rate ν s.c*C := by
    unfold centerCost corners
    simp only [Fan.B17Unit22.FanCentral.Payment.keys,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,weight,key_amount,add_zero]
    dsimp only [key,A,B,C]
    ring
  rw [form] at two ⊢
  unfold line
  push_cast
  linarith only [one,two,x,y,z,exactAngle,both]

structure Policy where
  nodes : Array Int
  blend : Array ℚ
  deriving Inhabited
def Policy.price (t : Policy) (j : Nat) : Int := if 17≤j ∧ j<27 then t.nodes[j-17]?.getD 0 else 0
def Policy.blendAt (t : Policy) (s : Payment) := t.blend[s.id-17]?.getD 0
def netTurn (t : Policy) (w : List Int) : ℚ :=
  ((currentStars w).map (fun z=>qr t.price z.center)).sum-(18668+12132)/100000
def Policy.ceiling (t : Policy) (w : List Int) : ℚ :=
  ((currentRows w).map (fun s=>line t.price (t.blendAt s) s)).sum+2*piUp (netTurn t w)
def Policy.inside (t : Policy) (w : List Int) := DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse.fits w && decide (
  (∀ s∈currentRows w,0≤t.blendAt s ∧ t.blendAt s≤1) ∧
  (∀ x∈gammaFor (currentRows w),t.price x.1=0))

theorem vanished_at (μ : Nat→Int) (ls : List Key) (p : Nat→Point) (hz : ∀ x∈ls,μ x.1=0) :
    (ls.map (weight (rate μ) p)).sum=0 := by
  induction ls with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,weight,rate,hz x (by simp),Int.cast_zero,zero_div,zero_mul,
      ih (fun y m=>hz y (by simp [m])),add_zero]

theorem total_at (μ : Nat→Int) (ls : List Link) :
    (ls.map (fun s=>rate μ s.center)).sum=(((ls.map (fun s=>qr μ s.center)).sum:ℚ):ℝ) := by
  rw [Rat.cast_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply,rate,qr,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat]

attribute [local irreducible] words currentRows currentStars gammaFor sourceWord atNode upperFace checksAt DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse.target in
set_option maxHeartbeats 450000 in
theorem upper {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    {i : Nat} (hit : words[i]?=some T.word) (past : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit.remaining T.word i=true)
    (t : Policy) (inner : insideCheck T.word=true) (fund : t.inside T.word=true) :
    adjusted (rate t.price) T.word (scaled d T.label)≤(t.ceiling T.word:ℝ) := by
  let p := scaled d T.label
  have bound := sound (rate t.price) T L cap inner (DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.original T L cap hit past)
  obtain ⟨fits,extra⟩ := Bool.and_eq_true_iff.mp fund
  obtain ⟨weights,zero⟩ := of_decide_eq_true extra
  have z : owners (rate t.price) T.word p=0 := vanished_at t.price (gammaFor (currentRows T.word)) p zero
  have localSum := sum_face_le (currentRows T.word) (centerCost (rate t.price) p) (fun s=>line t.price (t.blendAt s) s) (by
    intro s m
    have geom := s.actual_chart L D.incidences.recurs cap T.faces_mem ((of_decide_eq_true (Bool.and_eq_true_iff.mp inner).1).1 s m)
    have regular := Fan.B17Unit22.FanScalar.charged_at p (Fan.B17Unit22.FanTight.adjusted s) (Fan.B17Unit22.FanTight.checked_row m) geom
    have baseline : localScore p s≤(s.cap:ℝ)+1/1000 := by
      change localScore p s≤((s.cap-3/1000:ℚ):ℝ)+1/250 at regular
      push_cast at regular;linarith only [regular]
    have sentinel := List.all_eq_true.mp (Bool.and_eq_true_iff.mp fits).1 s m
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp (show DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse.target s∈DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse.sourceShapes from of_decide_eq_true sentinel)
    have match0 := congrArg (checksAt 8) eq
    simp only [DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse.target,DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse.retarget] at match0
    have valid := match0.symm.trans (List.all_eq_true.mp charts v mv)
    exact pay _ _ _ _ (weights s m) geom baseline (shifted_upper atNode p s _ (current_checks T.word m) valid geom))
  rw [DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.ceiling,z,add_zero,starTotal,total_at] at bound
  have net : (netTurn t T.word:ℝ)=
      (((currentStars T.word).map (fun z=>qr t.price z.center)).sum:ℚ)-
        (18668+12132)/100000 := by
    simp only [netTurn,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  have turns := turn_up (netTurn t T.word)
  rw [net] at turns
  simp only [Policy.ceiling,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  dsimp only [p] at localSum
  linarith only [localSum,bound,turns]

end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend
