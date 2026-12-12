module

public import DiskCovering.N24.Lower.B15.Rings.Phase.Network
public import DiskCovering.Energy.Schur.HermitianSchur

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase.PhaseCurvature
open DiskCovering.N24.Lower.B15.Rings.Phase.PhaseAffine DiskCovering.N24.Lower.B15.Rings.Phase.PhaseNetwork Exact.Certificate.CompactStream
open scoped BigOperators

abbrev QVec := Axis → ℚ

structure Term where
  weight : ℚ
  form : QVec

structure Modes where
  lowerCos : Array ℚ
  v₁ : Array ℚ
  v₂ : Array ℚ
  v₃ : Array ℚ
  b₃ : ℚ
  b₁ : ℚ
  b₂ : ℚ
  shift : ℚ
  den : ℕ

abbrev cap : ℚ := 9861/125000
abbrev piSqLow : ℚ := 9869604401089/10^12
abbrev piSqHigh : ℚ := 9869604401090/10^12

def lo (d : ℕ) : ℚ := max 0 (1-((15-d:ℕ):ℚ)*cap)
def hi (d : ℕ) : ℚ := min 1 ((d:ℚ)*cap)
def unit (p : Port) (i : Axis) : ℚ := if i.succ=p then 1 else 0

def pairForm (p : Pairs) (i : Axis) := unit p.2 i-unit p.1 i
def scaledCurvature (w b : ℚ) := 8*w*b*(if 0≤b then piSqLow else piSqHigh)

def pairsAt (W : Energy.Graph.RoundedSchur.Matrix 70) (m : Modes) : List Term :=
  (List.finRange 15).flatMap (fun i => (List.finRange 15).map
    (fun j => ⟨scaledCurvature ((if i < j then (W (port i) (port j):ℚ) else 0)/scale)
      (m.lowerCos.getD (j.val-i.val-1) (-1)),pairForm (i,j)⟩))

def pairs (n : Net) (m : Modes) : List Term := pairsAt (result n) m

def penalties (m : Modes) : List Term :=
  [⟨m.b₁,fun i => m.v₁.getD i.val 0⟩,⟨m.b₂,fun i => m.v₂.getD i.val 0⟩,⟨m.b₃,fun i => m.v₃.getD i.val 0⟩] ++
    (List.finRange 14).map (fun j => ⟨m.shift,fun i => if i=j then 1 else 0⟩)

def matrix (ts : List Term) (i j : Axis) : ℚ :=
  (ts.map (fun t => t.weight*t.form i*t.form j)).sum

@[inline] def integralGram (d : ℕ) (get : Axis → Axis → ℚ) : Bool :=
  decide (0 < d ∧ ∀ i j, get i j = ((get i j).num : ℚ)) &&
    Energy.Schur.Exact.HermitianSchur.checkSymmetricInt (fun i j => (get i j).num)

def gramCheck (ts : List Term) (d : ℕ) : Bool :=
  let a := Array.ofFn (fun i : Axis => Array.ofFn (fun j : Axis => matrix ts i j*d))
  integralGram d (fun i j => (a.getD i.val #[]).getD j.val 0)

def checkAt (W : Energy.Graph.RoundedSchur.Matrix 70) (m : Modes) :=
  decide (m.lowerCos.size=14 ∧ m.v₁.size=14 ∧ m.v₂.size=14 ∧ m.v₃.size=14 ∧
    0≤m.b₁ ∧ 0≤m.b₂ ∧ 0≤m.b₃ ∧ 0≤m.shift ∧ ∀ i : Fin 14,
      Energy.Analytic.CosineCurvature.check (lo (i.val+1)) (hi (i.val+1)) (m.lowerCos.getD i.val (-1))=true) &&
    gramCheck (pairsAt W m ++ penalties m) m.den

def check (n : Net) (m : Modes) := checkAt (result n) m

noncomputable def value (ts : List Term) (x : Axis → ℝ) : ℝ :=
  (ts.map (fun t => (t.weight:ℝ)*(∑ i,(t.form i:ℝ)*x i)^2)).sum

private theorem matrix_value (ts : List Term) (x : Axis → ℝ) :
    (∑ i,∑ j, (matrix ts i j:ℝ)*x i*x j)=value ts x := by
  induction ts with
  | nil => simp [matrix,value]
  | cons t ts ih =>
    have add (i j : Axis) : matrix (t::ts) i j=t.weight*t.form i*t.form j+matrix ts i j := rfl
    simp only [add,Rat.cast_add,Rat.cast_mul,add_mul,Finset.sum_add_distrib,ih,
      value,List.map_cons,List.sum_cons]
    congr 1
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem gram_sound (ts : List Term) (d : ℕ) (h : gramCheck ts d=true) (x : Axis → ℝ) :
    0≤value ts x := by
  let A (i j : Axis) := (matrix ts i j*(d:ℚ)).num
  let rows := Array.ofFn (fun i : Axis => Array.ofFn (fun j : Axis => matrix ts i j * d))
  let get (i j : Axis) := (rows.getD i.val #[]).getD j.val 0
  have eq (i j : Axis) : get i j = matrix ts i j * d := by
    simp [get, rows, Array.getD_eq_getD_getElem?]
  have sound (g : Axis → Axis → ℚ) (ok : integralGram d g = true) :
      (0 < d ∧ ∀ i j, g i j = ((g i j).num : ℚ)) ∧
        Energy.Schur.Exact.HermitianSchur.checkSymmetricInt (fun i j => (g i j).num) = true := by
    unfold integralGram at ok
    have ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨of_decide_eq_true a, b⟩
  have ok : integralGram d get = true := h
  obtain ⟨⟨hd, hentry⟩, h₂⟩ := sound get ok
  have ha (i j : Axis) : matrix ts i j * (d : ℚ) = (A i j : ℚ) := by
    simpa only [eq, A] using hentry i j
  have hA : (fun i j => (get i j).num) = A := by
    funext i j
    rw [eq]
  have hh := Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound A (hA ▸ h₂) x
  have he (i j) : (A i j:ℝ)=(d:ℝ)*(matrix ts i j:ℝ) := by
    have a := congrArg (fun q : ℚ => (q:ℝ)) (ha i j)
    push_cast at a
    linarith only [a,mul_comm (d:ℝ) (matrix ts i j:ℝ)]
  have term (i j : Axis) : (A i j:ℝ)*x i*x j=(d:ℝ)*((matrix ts i j:ℝ)*x i*x j) := by
    rw [he]; ring
  simp_rw [term] at hh
  have identity : (∑ i,∑ j,(d:ℝ)*((matrix ts i j:ℝ)*x i*x j)) =
      (d:ℝ)*value ts x := by rw [←matrix_value]; simp only [Finset.mul_sum]
  rw [identity] at hh
  exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast hd : (0:ℝ)<d)

theorem curvature_sound (n : Net) (m : Modes) (h : check n m=true) (x : Axis → ℝ) :
    -value (penalties m) x ≤ value (pairs n m) x := by
  have b := gram_sound _ _ (Bool.and_eq_true_iff.mp h).2 x
  change 0 ≤ value (pairs n m ++ penalties m) x at b
  simp only [value,List.map_append,List.sum_append] at b ⊢
  linarith

theorem scaled_le (w b : ℚ) (hw : 0≤w) :
    (scaledCurvature w b:ℝ) ≤ 8*Real.pi^2*(w:ℝ)*(b:ℝ) := by
  have a : (piSqLow:ℝ)≤Real.pi^2 := by
    have p := Real.pi_gt_d20
    norm_num at p
    have hlow : 0 ≤ (157079632679489661923/50000000000000000000 : ℝ) := by norm_num
    have hp := mul_self_le_mul_self hlow p.le
    norm_num [piSqLow] at hp ⊢
    nlinarith only [hp]
  have z : Real.pi^2≤(piSqHigh:ℝ) := by
    have p := Real.pi_lt_d20
    norm_num [piSqHigh] at *
    nlinarith [mul_self_le_mul_self Real.pi_pos.le p.le]
  have wr : 0≤(w:ℝ) := by exact_mod_cast hw
  by_cases hb : 0≤b
  · have br : 0≤(b:ℝ) := by exact_mod_cast hb
    have hz := mul_le_mul_of_nonneg_left a (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) wr) br)
    simpa [scaledCurvature,hb,mul_comm,mul_assoc,mul_left_comm] using hz
  · have br : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hb)
    have hz := mul_le_mul_of_nonpos_left z (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num : (0:ℝ)≤8) wr) br)
    simpa [scaledCurvature,hb,mul_comm,mul_assoc,mul_left_comm] using hz

theorem tangent (m : Modes) (n : Net) (ok : check n m=true) (k : Fin 14) (w : ℚ) (hw : 0≤w)
    (a x : ℝ) (ha : a∈Set.Icc (lo (k.val+1):ℝ) (hi (k.val+1)))
    (hx : x∈Set.Icc (lo (k.val+1):ℝ) (hi (k.val+1))) :
    let c := m.lowerCos.getD k.val (-1)
    2*(w:ℝ)*(1-Real.cos (2*Real.pi*a))+4*Real.pi*w*Real.sin (2*Real.pi*a)*(x-a)+
      (scaledCurvature w c:ℝ)/2*(x-a)^2 ≤ 2*w*(1-Real.cos (2*Real.pi*x)) := by
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have a₁ := Energy.Analytic.CosineCurvature.pair_tangent _ _ _ (all k) w a x (by exact_mod_cast hw) ha hx
  have a₂ := mul_le_mul_of_nonneg_right (scaled_le w (m.lowerCos.getD k.val (-1)) hw) (sq_nonneg (x-a))
  dsimp
  linarith only [a₁,a₂]

def read : Reader Modes := fun c => do
  let (v,c) ← readMany B16.StressPacket.readRat 14 c
  let (x,c) ← readMany B16.StressPacket.readRat 14 c
  let (y,c) ← readMany B16.StressPacket.readRat 14 c
  let (z,c) ← readMany B16.StressPacket.readRat 14 c
  let (u,c) ← B16.StressPacket.readRat c
  let (w,c) ← B16.StressPacket.readRat c
  let (t,c) ← B16.StressPacket.readRat c
  let (e,c) ← B16.StressPacket.readRat c
  let (d,c) ← readNat c
  return (⟨v.toArray,x.toArray,y.toArray,z.toArray,t,u,w,e,d⟩,c)

end DiskCovering.N24.Lower.B15.Rings.Phase.PhaseCurvature
