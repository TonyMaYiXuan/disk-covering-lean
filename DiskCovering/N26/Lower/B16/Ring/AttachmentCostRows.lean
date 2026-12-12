module

public import DiskCovering.N26.Lower.B16.Ring.AttachmentCostCells

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentCosts
open DiskCovering.N26.Lower.Exact (workingUpper)

open DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain DiskCovering.N26.Lower.Residual.Star DiskCovering.Exact.Interval
open DiskCovering.N26.Lower.Residual.Star.Envelope (Association Table testUp testUp_sound radiusCap radiusCap_sound smallTree smallTree_sound Q readTable)
noncomputable section

def deepUp (r : ℚ) (t : Bounds) : ℚ := if t.hi≤r-1 then 0 else testUp r t

private theorem deep_sound {r : ℚ} (rad : 1<r) {t : Bounds} {x : ℝ}
    (admissible : t.hi≤r-1 ∨ 0<t.lo) (hx : Contains t x) (positive : 0≤x) :
    testAperture (r:ℝ) x ≤ (deepUp r t:ℝ) := by
  unfold deepUp
  split_ifs with far
  · by_cases xzero : x=0
    · simp [testAperture,xzero]
    · have xpos : 0<x := lt_of_le_of_ne positive (Ne.symm xzero)
      have rpos : (0:ℝ)<r := by exact_mod_cast (lt_trans zero_lt_one rad)
      have e : (t.hi:ℝ)≤(r:ℝ)-1 := by exact_mod_cast far
      have sep : 1≤(r:ℝ)-x := by linarith only [e,hx.2]
      have one : 1≤((r:ℝ)^2+x^2-1)/(2*(r:ℝ)*x) :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith only [mul_self_le_mul_self zero_le_one sep])
      simp [testAperture,xzero,Real.arccos_of_one_le one]
  · exact testUp_sound rad (admissible.resolve_left far) hx

def extraUp (r : ℚ) : ℚ := if Q-2<r then radiusCap r else 0

private theorem extra_sound {r : ℚ} (rad : 1<r) :
    (if 1/workingUpper-2<(r:ℝ) then Real.arcsin (1/(r:ℝ)) else 0)≤(extraUp r:ℝ) := by
  have q : (Q:ℝ)=1/workingUpper := by norm_num [Q,workingUpper]
  by_cases ch : Q-2<r
  · have e : (Q:ℝ)-2<(r:ℝ) := by exact_mod_cast ch
    rw [←q,ite_eq_left e,extraUp,ite_eq_left ch]
    exact radiusCap_sound rad
  · have e : (r:ℝ)≤(Q:ℝ)-2 := by exact_mod_cast (le_of_not_gt ch)
    rw [←q,ite_eq_right (not_lt.mpr e),extraUp,ite_eq_right ch,Rat.cast_zero]

def fixedMoney (cs : List (Nat × Nat)) (t : Bounds) : ℚ :=
  (cs.map (fun q => (q.2:ℚ)*(deepUp ((q.1:ℚ)/40) t+extraUp ((q.1:ℚ)/40)))).sum

def deepOK (cs : List (Nat × Nat)) (t : Bounds) : Bool :=
  cs.all (fun q => decide (40<q.1 ∧ (t.hi≤(q.1:ℚ)/40-1 ∨ 0<t.lo)))

private theorem fixed_sound (cs : List (Nat × Nat)) {t : Bounds} {x : ℝ}
    (ok : deepOK cs t=true) (hx : Contains t x) (x0 : 0≤x) :
    (cs.map (fun q => (q.2:ℝ)*testAperture ((q.1:ℝ)/40) x)).sum +
      (cs.map (fun q => (q.2:ℝ)*(if 1/workingUpper-2<(q.1:ℝ)/40 then Real.arcsin (1/((q.1:ℝ)/40)) else 0))).sum ≤
      (fixedMoney cs t:ℝ) := by
  induction cs with
  | nil => simp [fixedMoney]
  | cons q tail ih =>
    obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨rpos,admissible⟩ := of_decide_eq_true h
    have hr : (1:ℚ)<(q.1:ℚ)/40 := by
      have z : (40:ℚ)<q.1 := by exact_mod_cast rpos
      linarith
    have low := deep_sound hr admissible hx x0
    have ext := extra_sound hr
    simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at low ext
    have first := mul_le_mul_of_nonneg_left (add_le_add low ext) (Nat.cast_nonneg q.2 : (0:ℝ)≤q.2)
    simp only [fixedMoney,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    have tailBound := ih rest
    unfold fixedMoney at tailBound
    linarith only [first,tailBound]

def weight (cs : List (Nat × Nat)) : Nat := (cs.map Prod.snd).sum

private theorem weight_real (cs : List (Nat × Nat)) :
    (weight cs:ℝ)=(cs.map (fun q => (q.2:ℝ))).sum := by
  induction cs with
  | nil => simp [weight]
  | cons q tail ih => simpa [weight] using congrArg (fun y : ℝ => (q.2:ℝ)+y) ih

structure Packet where
  charges : Charges
  code : Exact.Certificate.CompactStream.Payload

def edge : ℚ := 5-Q

def piLower : ℚ := 314159265358979323846/10^20

def upper (s : Charges) : Nat := max (8*s.single+8*s.unused) (6*s.single+2*s.double+9*s.unused)

def rowCheck (row : DiskCovering.N26.Lower.Residual.Sources.Tree) (packet : Packet) : Bool :=
  match bounds row,prices row,Exact.Certificate.CompactStream.parse packet.code (readTable 22) with
  | some (lo,hi),some p,some f =>
    let xl := edge*lo/8192
    let xh := edge*hi/8192
    let s := packet.charges
    decide (0≤p.quadratic ∧ p.mix≤1000000 ∧
      fixedMoney p.circles ⟨xl,xh⟩ + upper s <
        piLower*(1000000+p.outer+p.star+weight p.circles)) &&
      measuresOK p.circles && deepOK p.circles ⟨xl,xh⟩ &&
      smallTree (fun l h => decide (0<l ∧ ownUp p ⟨l,h⟩≤s.unused)) 21 (326/100) (427/100) &&
      evalTree p s xl xh f (126/100) (427/100)
  | _,_,_ => false

theorem row_sound {row : DiskCovering.N26.Lower.Residual.Sources.Tree} {packet : Packet} {p : Prices} {x : ℝ}
    (ok : rowCheck row packet=true) (read : prices row=some p) (loc : located row x) :
    Nonempty (LocalBounds p x) := by
  obtain ⟨a,b,bnd,low,high⟩ := loc
  cases decoded : Exact.Certificate.CompactStream.parse packet.code (readTable 22) with
  | none => simp [rowCheck,bnd,read,decoded] at ok
  | some f =>
    let xl : ℚ := edge*a/8192
    let xh : ℚ := edge*b/8192
    let s := packet.charges
    simp only [rowCheck,bnd,read,decoded,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨gamma,mix,gap⟩,meas⟩,deep⟩,owners⟩,cells⟩ := ok
    have e : (edge:ℝ)=5-1/workingUpper := by norm_num [edge,Q,workingUpper]
    have hx : Contains ⟨xl,xh⟩ x := by
      constructor
      · simpa [xl,e] using low
      · simpa [xh,e] using high.le
    have nonneg : 0≤xl := by
      have ep : 0≤edge := by norm_num [edge,Q]
      dsimp [xl]; positivity
    have xx : 0≤x := (show (0:ℝ)≤xl by exact_mod_cast nonneg).trans hx.1
    refine ⟨⟨s.single,s.double,s.unused,?_,?_,?_⟩⟩
    · intro o bound
      apply smallTree_sound (P:=fun y => ownerCost p y≤(s.unused:ℝ)) (fun chk y hy => ?_) owners
        (by simpa only [Contains,Rat.cast_div,Rat.cast_ofNat,Set.mem_Icc] using bound)
      obtain ⟨pos,up⟩ := of_decide_eq_true chk
      exact (own_sound p meas pos hy).trans (by exact_mod_cast up)
    · intro q eq rep
      exact evalTree_sound p s f gamma mix meas nonneg cells q
        (by simpa only [Contains,Rat.cast_div,Rat.cast_ofNat,Set.mem_Icc] using q.t_range)
        (by simpa only [eq,Set.mem_Icc,Contains] using hx) rep
    · have fixed : circleCost p x+extraCost p≤(fixedMoney p.circles ⟨xl,xh⟩:ℝ) := fixed_sound _ deep hx xx
      let total : Nat := 1000000+p.outer+p.star+weight p.circles
      have strict : (fixedMoney p.circles ⟨xl,xh⟩:ℝ)+(upper s:ℝ)<(piLower:ℝ)*(total:ℝ) := by
        dsimp [total]; exact_mod_cast gap
      have pi : (piLower:ℝ)≤Real.pi := by norm_num [piLower]; linarith only [Real.pi_gt_d20]
      have up := strict.trans_le (mul_le_mul_of_nonneg_right pi (Nat.cast_nonneg total))
      have charge : (upper s:ℝ)=max (8*(s.single:ℝ)+8*(s.unused:ℝ))
          (6*(s.single:ℝ)+2*(s.double:ℝ)+9*(s.unused:ℝ)) := by simp [upper,Nat.cast_max]
      have ts : (total:ℝ)=1000000+(p.outer:ℝ)+(p.star:ℝ)+(p.circles.map (fun q => (q.2:ℝ))).sum := by
        simp [total,weight_real]
      rw [←charge,←ts]
      linarith only [up,fixed]

def paired : List DiskCovering.N26.Lower.Residual.Sources.Tree → List Packet → Bool
  | [],[] => true
  | r::rs,c::cs => rowCheck r c && paired rs cs
  | _,_ => false

theorem paired_sound {rs : List DiskCovering.N26.Lower.Residual.Sources.Tree} {cs : List Packet} (h : paired rs cs=true)
    {row : DiskCovering.N26.Lower.Residual.Sources.Tree} (mem : row∈rs) {p : Prices} {x : ℝ} (read : prices row=some p)
    (loc : located row x) : Nonempty (LocalBounds p x) := by
  induction rs generalizing cs with
  | nil => simp at mem
  | cons r rs ih =>
    cases cs with
    | nil => simp [paired] at h
    | cons c cs =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp mem with eq|tail
      · subst row; exact row_sound one read loc
      · exact ih rest tail

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentCosts
