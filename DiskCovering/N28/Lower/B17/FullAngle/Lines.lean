module

public import DiskCovering.N28.Lower.B17.FullAngle.MeshData
public import DiskCovering.N28.Lower.B17.FullAngle.LineData
public import DiskCovering.Energy.Simplex.SignedCircleCertificate
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.Algebra.Order.Floor.Ring
meta import DiskCovering.N28.Lower.B17.FullAngle.MeshData
meta import DiskCovering.N28.Lower.B17.FullAngle.LineData
meta import DiskCovering.Energy.Simplex.SignedCircleCertificate

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FullAngle
open DiskCovering.Energy.Simplex.SignedCircleCertificate
open scoped BigOperators

abbrev G : Nat := 2048
abbrev P : ℚ := 10^10
abbrev V : ℚ := 10^14
abbrev T : ℚ := 10^7
def left (j : Fin G) : ℚ := (j.val:ℚ)/G
def right (j : Fin G) : ℚ := (j.val+1:ℚ)/G
def middle (j : Fin G) : ℚ := (2*j.val+1:ℚ)/(2*G)
def radiusQ : ℚ := 1/(2*G)
def mesh : Array Int := (Exact.Certificate.CompactData.parse MeshData.payload (Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readInt)).getD #[]
def entry (j : Fin G) (k : Nat) : ℚ := (mesh.getD (3*j.val+k) 0 : ℚ)/V

def slopeBounds (j : Fin G) : Exact.Interval.Bounds :=
  let s := Exact.Interval.RationalTrig.sinTurnBounds (middle j)
  Exact.Interval.scaleBounds (Exact.Interval.mulBounds ⟨piLower,piUpper⟩ ⟨s.1,s.2⟩) 2

def MeshValid (j : Fin G) : Prop :=
  0 ≤ middle j ∧ middle j ≤ 1 ∧
  entry j 0 ≤ 1-(Exact.Interval.RationalTrig.cosTurnBounds (middle j)).2 ∧
  entry j 1-entry j 2 ≤ (slopeBounds j).lo ∧ (slopeBounds j).hi ≤ entry j 1+entry j 2

instance (j : Fin G) : Decidable (MeshValid j) := by unfold MeshValid; infer_instance

theorem mesh_checked : ∀ j : Fin G, MeshValid j := by native_decide

structure Line where
  lo : Nat
  hi : Nat
  a : Int
  b : Int

def lineReader : Exact.Certificate.CompactData.Reader Line := fun c=>do
  let (lo,c)←Exact.Certificate.CompactData.readNat c
  let (hi,c)←Exact.Certificate.CompactData.readNat c
  let (a,c)←Exact.Certificate.CompactData.readInt c
  let (b,c)←Exact.Certificate.CompactData.readInt c
  return (⟨lo,hi,a,b⟩,c)

def lines : Array Line := (Exact.Certificate.CompactData.parse LineData.payload (Exact.Certificate.CompactData.readArray lineReader)).getD #[]
def Line.low (l : Line) : ℚ := (l.lo:ℚ)/T
def Line.high (l : Line) : ℚ := (l.hi:ℚ)/T
def Line.slope (l : Line) : ℚ := (l.a:ℚ)/P
def Line.offset (l : Line) : ℚ := (l.b:ℚ)/V

def lineEnd (l : Line) (j : Fin G) (x : ℚ) : Prop :=
  l.offset + l.slope*x ≤ entry j 0 + entry j 1*(x-middle j) - entry j 2*radiusQ - 20*radiusQ^2

instance (l : Line) (j : Fin G) (q : ℚ) : Decidable (lineEnd l j q) := by unfold lineEnd; infer_instance

def lineValid (l : Line) : Bool := decide (l.lo ≤ l.hi ∧ l.hi ≤ 10^7) &&
  (List.finRange G).all fun j =>
    if l.lo*G ≤ (j.val+1)*10^7 ∧ j.val*10^7 ≤ l.hi*G then
      let lo:=max l.low (left j)
      let hi:=min l.high (right j)
      decide (lineEnd l j lo ∧ lineEnd l j hi)
    else true

theorem lines_checked : lines.toList.all lineValid = true := by native_decide

private theorem in_mesh {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ j : Fin G, (left j:ℝ) ≤ x ∧ x ≤ (right j:ℝ) := by
  by_cases he : x=1
  · subst x
    exact ⟨⟨2047,by decide⟩,by norm_num [left],by norm_num [right]⟩
  let y := x*(G:ℝ)
  have hy : 0≤y := by dsimp [y]; positivity
  have hlt : y < (G:ℝ) := by dsimp [y]; nlinarith only [lt_of_le_of_ne h1 he]
  have hn := Nat.floor_le hy
  have hp := Nat.lt_floor_add_one y
  have hk : ⌊y⌋₊<G := by exact_mod_cast (hn.trans_lt hlt)
  refine ⟨⟨⌊y⌋₊,hk⟩,?_,?_⟩
  · change (((⌊y⌋₊:ℚ)/2048:ℚ):ℝ) ≤ x
    push_cast
    have hn' : (⌊y⌋₊ : ℝ) ≤ x * 2048 := hn
    linarith only [hn']
  · change x ≤ ((((⌊y⌋₊:ℚ)+1)/2048:ℚ):ℝ)
    push_cast
    have hp' : x * 2048 < (⌊y⌋₊ : ℝ) + 1 := hp
    linarith only [hp']

private theorem local_lower (j : Fin G) {x : ℝ} (hx : (left j:ℝ) ≤ x)
    (hx' : x ≤ (right j:ℝ)) :
    (entry j 0:ℝ)+(entry j 1:ℝ)*(x-(middle j:ℝ))-(entry j 2:ℝ)*(radiusQ:ℝ)-
      20*(radiusQ:ℝ)^2 ≤ 1-Real.cos (2*Real.pi*x) := by
  obtain ⟨hm0,hm1,hf,hlo,hhi⟩ := mesh_checked j
  have hsv := Exact.Interval.RationalTrig.sinTurn_enclosed (middle j) ⟨hm0,hm1⟩
  have hcv := Exact.Interval.RationalTrig.cosTurn_enclosed (middle j) ⟨hm0,hm1⟩
  have hf' : (entry j 0:ℝ) ≤ 1-Real.cos (2*Real.pi*(middle j:ℝ)) := by
    have h : (entry j 0:ℝ) ≤ 1-((Exact.Interval.RationalTrig.cosTurnBounds (middle j)).2:ℝ) := by exact_mod_cast hf
    linarith only [h,hcv.2]
  let d := 2*Real.pi*Real.sin (2*Real.pi*(middle j:ℝ))
  have hd : Exact.Interval.Contains (slopeBounds j) d := by
    have hp : Exact.Interval.Contains ⟨piLower,piUpper⟩ Real.pi := pi_bounds
    have hs : Exact.Interval.Contains ⟨(Exact.Interval.RationalTrig.sinTurnBounds (middle j)).1,
        (Exact.Interval.RationalTrig.sinTurnBounds (middle j)).2⟩ (Real.sin (2*Real.pi*(middle j:ℝ))) := hsv
    simpa [slopeBounds,d,mul_comm,mul_left_comm,mul_assoc] using
      Exact.Interval.scaleBounds_contains (Exact.Interval.mulBounds_contains hp hs) (2:ℚ)
  have hl : (entry j 1:ℝ)-(entry j 2:ℝ) ≤ ((slopeBounds j).lo:ℝ) := by exact_mod_cast hlo
  have hh : ((slopeBounds j).hi:ℝ) ≤ (entry j 1:ℝ)+(entry j 2:ℝ) := by exact_mod_cast hhi
  have herr : |d-(entry j 1:ℝ)| ≤ (entry j 2:ℝ) := abs_le.mpr ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have hlc : (left j:ℝ)=(middle j:ℝ)-(radiusQ:ℝ) := by unfold left middle radiusQ; push_cast; ring
  have hrc : (right j:ℝ)=(middle j:ℝ)+(radiusQ:ℝ) := by unfold right middle radiusQ; push_cast; ring
  have hdX : |x-(middle j:ℝ)| ≤ (radiusQ:ℝ) := abs_le.mpr ⟨by linarith only [hx,hlc],by linarith only [hx',hrc]⟩
  have hp := mul_le_mul herr hdX (abs_nonneg _) ((abs_nonneg _).trans herr)
  rw [← abs_mul] at hp
  have hlin := (abs_le.mp hp).1
  have hsquare : (x-(middle j:ℝ))^2 ≤ (radiusQ:ℝ)^2 := sq_le_sq' (abs_le.mp hdX).1 (abs_le.mp hdX).2
  have hpi : 2*Real.pi^2 ≤ 20 := by
    have hs := mul_self_le_mul_self Real.pi_pos.le Real.pi_lt_d6.le
    nlinarith only [hs]
  have hquad := mul_le_mul hpi hsquare (sq_nonneg _) (by norm_num : (0:ℝ)≤20)
  have hTaylor := DiskCovering.Energy.Analytic.SignedCircleTangent.signed_turn_tangent
    (lo:=min (middle j:ℝ) x) (hi:=max (middle j:ℝ) x) (a:=(middle j:ℝ)) (x:=x) (k:=1) (m:= -1)
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
    (fun y _ => by simpa using Real.neg_one_le_cos (2*Real.pi*y))
  dsimp [d] at hlin
  nlinarith only [hTaylor,hf',hlin,hquad]

/-- A checked original line bounds the true cosine cost at every point of its closed turn interval. -/
theorem line_lower {l : Line} (ok : lineValid l=true) {x : ℝ}
    (hlo : (l.low:ℝ) ≤ x) (hhi : x ≤ (l.high:ℝ)) :
    (l.offset:ℝ)+(l.slope:ℝ)*x ≤ 1-Real.cos (2*Real.pi*x) := by
  obtain ⟨hbox,hj⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,hle⟩ : l.lo≤l.hi ∧ l.hi≤10^7 := of_decide_eq_true hbox
  have hl0 : 0 ≤ l.low := by unfold Line.low; positivity
  have hh1 : l.high≤1 := by unfold Line.high T; exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast hle)
  have h0 : (0:ℝ)≤l.low := by exact_mod_cast hl0
  have h1 : (l.high:ℝ)≤1 := by exact_mod_cast hh1
  obtain ⟨j,hjx,hxj⟩ := in_mesh (h0.trans hlo) (hhi.trans h1)
  have h₁ : l.low ≤ right j := by exact_mod_cast (hlo.trans hxj)
  have h₂ : left j ≤ l.high := by exact_mod_cast (hjx.trans hhi)
  have hit : l.lo*G ≤ (j.val+1)*10^7 ∧ j.val*10^7 ≤ l.hi*G := by
    unfold Line.low right T at h₁
    unfold left Line.high T at h₂
    constructor
    · exact_mod_cast ((div_le_div_iff₀ (by norm_num) (by norm_num)).mp h₁)
    · exact_mod_cast ((div_le_div_iff₀ (by norm_num) (by norm_num)).mp h₂)
  have h := List.all_eq_true.mp hj j (List.mem_finRange j)
  rw [ite_eq_left hit] at h
  obtain ⟨ha,hb⟩ : lineEnd l j (max l.low (left j)) ∧ lineEnd l j (min l.high (right j)) := of_decide_eq_true h
  have ha' : ((max l.low (left j) : ℚ):ℝ) ≤ x := by simpa using max_le hlo hjx
  have hb' : x ≤ ((min l.high (right j):ℚ):ℝ) := by simpa using le_min hhi hxj
  have castEnd (q : ℚ) (hq : lineEnd l j q) :
      (l.offset:ℝ)+(l.slope:ℝ)*(q:ℝ) ≤ (entry j 0:ℝ)+(entry j 1:ℝ)*((q:ℝ)-(middle j:ℝ))-
        (entry j 2:ℝ)*(radiusQ:ℝ)-20*(radiusQ:ℝ)^2 := by
    unfold lineEnd at hq
    exact_mod_cast hq
  apply le_trans _ (local_lower j hjx hxj)
  by_cases hs : (l.slope:ℝ) ≤ (entry j 1:ℝ)
  · have hh := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ha')
    nlinarith only [hh,castEnd _ ha]
  · have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hb')
    nlinarith only [hh,castEnd _ hb]

end DiskCovering.N28.Lower.B17.FullAngle
