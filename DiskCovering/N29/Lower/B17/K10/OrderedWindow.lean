module

public import DiskCovering.N29.Lower.B17.K10.OrderedLeafCertified
public import DiskCovering.Exact.Root.IntegerDifferenceClosure
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
meta import DiskCovering.N29.Lower.B17.K10.OrderedLeafCertified

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Tree
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length length_nonneg vsub)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf
open Exact.Root.IntegerDifferenceClosure
open scoped BigOperators Fin.NatCast
noncomputable section

abbrev D : Int := 1000000
abbrev Top : Int := 18000000
abbrev Short := Fin 9
structure Span where
  i : Vertex
  k : Short
  deriving Inhabited, DecidableEq
def Span.stop (v : Span) := v.i+(v.k.val:Vertex)
def Span.wrap (v : Span) : Int := if v.stop<v.i then 1 else 0
def Span.turn (v : Span) (g : Vertex→ℝ) := forward g v.k.val v.i

theorem interval {p g} (G : PhysicalGaps p g) (n : Nat) (i : Vertex) :
    0≤forward g n i ∧ forward g n i≤(n:ℝ)*(H:ℝ) := by
  induction n with
  | zero=>simp [forward,arc]
  | succ n ih=>
    have add : forward g (n+1) i=forward g n i+g (i+(n:Vertex))/(2*Real.pi) := by simp [forward,arc,add_div]
    have gg:=G.bounded (i+(n:Vertex))
    have pi:0<2*Real.pi:=by positivity
    have b:g (i+(n:Vertex))/(2*Real.pi)≤(H:ℝ) := by
      apply (div_le_iff₀ pi).mpr
      have h:(turnCap:ℝ)≤(H:ℝ):=by norm_num [turnCap,H]
      linarith only [gg.2,mul_le_mul_of_nonneg_left h pi.le]
    rw [add];push_cast
    exact ⟨add_nonneg ih.1 (div_nonneg gg.1 pi.le),by linarith only [ih.2,b]⟩

def anglePrefix (g : Vertex→ℝ) (n : Nat) := forward g n 0

theorem coefficients : ∀ i : Vertex,∀ k : Short,∀ j : Vertex,
    let v : Span:=⟨i,k⟩
    (tally i k.val).coeff j=(tally 0 v.stop.val).coeff j-(tally 0 i.val).coeff j+(v.wrap:ℚ) := by native_decide

theorem tally_zero (i : Vertex) (k : Nat) : (tally i k).base=0 := by
  induction k with
  | zero=>rfl
  | succ k h=>simp [tally,Leaf.Linear.add,single,h]

theorem span_id {p g} (G : PhysicalGaps p g) (v : Span) :
    v.turn g=anglePrefix g v.stop.val-anglePrefix g v.i.val+(v.wrap:ℝ) := by
  let y:=mass g
  have total:∑ i,y i=1:=by simp only [y,mass,←Finset.sum_div,G.winding,div_self (by positivity : 2*Real.pi≠0)]
  have h (j : Vertex) : ((tally v.i v.k.val).coeff j:ℝ) =
      ((tally 0 v.stop.val).coeff j:ℝ)-((tally 0 v.i.val).coeff j:ℝ)+(v.wrap:ℝ) := by
    exact_mod_cast coefficients v.i v.k j
  dsimp [Span.turn,anglePrefix]
  rw [←tally_val,←tally_val,←tally_val]
  simp only [Leaf.Linear.value,tally_zero,Rat.cast_zero,zero_add,h,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  change _ + (v.wrap:ℝ)*(∑ j,y j)=_
  rw [total,mul_one]

structure Gate where
  span : Span
  low : Int
  high : Int
  deriving Inhabited
def Gate.holds (v : Gate) (g : Vertex→ℝ) := (v.low:ℝ)≤D*v.span.turn g ∧ (D:ℝ)*v.span.turn g≤v.high
def Gate.edges (v : Gate) : List Exact.Root.IntegerDifferenceClosure.Edge :=
  [⟨v.span.i.val,v.span.stop.val,v.high-D*v.span.wrap⟩,
   ⟨v.span.stop.val,v.span.i.val,D*v.span.wrap-v.low⟩]

def angle (g : Vertex→ℝ) (i : Nat) := (D:ℝ)*anglePrefix g i

theorem edge_sound {p g} (G : PhysicalGaps p g) (v : Gate) (ok : v.holds g) :
    ∀ e∈v.edges,angle g e.target-angle g e.source≤(e.weight:ℝ) := by
  obtain ⟨a,b⟩:=ok
  norm_num [D] at a b
  have eq:=span_id G v.span
  intro e mem
  simp only [Gate.edges,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> dsimp [angle] <;> push_cast <;> linarith only [eq,a,b]

def gaps : List Gate := (List.finRange 17).map fun i=>⟨⟨i,1⟩,0,71151⟩
theorem gaps_sound {p g} (G : PhysicalGaps p g) : ∀ v∈gaps,v.holds g := by
  intro v h
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
  have rr:=interval G 1 i
  norm_num [Gate.holds,Span.turn,H] at rr ⊢
  exact ⟨by linarith only [rr.1],by linarith only [rr.2]⟩

abbrev Mat:=Array (Array Int)
def close (conditions : List Gate) := run (B:=17) Top ((gaps++conditions).flatMap Gate.edges)
def lower (m : Mat) (v : Span) := D*v.wrap - matrixGet Top m v.stop v.i
def upper (m : Mat) (v : Span) := D*v.wrap + matrixGet Top m v.i v.stop

theorem closure {p g} (G : PhysicalGaps p g) (cs : List Gate) (bound : ∀ c∈cs,c.holds g) (v : Span) :
    (lower (close cs) v:ℝ)≤(D:ℝ)*v.turn g ∧ (D:ℝ)*v.turn g≤(upper (close cs) v:ℝ) := by
  have all (e) (he:e∈(gaps++cs).flatMap Gate.edges) : angle g e.target-angle g e.source≤(e.weight:ℝ) := by
    obtain ⟨z,h,m⟩:=List.mem_flatMap.mp he
    exact edge_sound G z ((List.mem_append.mp h).elim (gaps_sound G z) (bound z)) _ m
  have b (i j : Vertex) : angle g j.val-angle g i.val≤(Top:ℝ) := by
    have lo:=(interval G i.val 0).1;have hi:=(interval G j.val 0).2
    have size:(j.val:ℝ)≤17 := by exact_mod_cast j.isLt.le
    change (1000000 : ℝ) * forward g j.val 0 - 1000000 * forward g i.val 0 ≤ 18000000
    norm_num [H] at hi
    linarith only [lo,hi,size]
  have e := Exact.Root.IntegerDifferenceClosure.sound Top _ (angle g) b all
  have id:=span_id G v
  have hi:=e v.i v.stop;have lo:=e v.stop v.i
  change angle g v.stop.val-angle g v.i.val≤(matrixGet Top (close cs) v.i v.stop:ℝ) at hi
  change angle g v.i.val-angle g v.stop.val≤(matrixGet Top (close cs) v.stop v.i:ℝ) at lo
  dsimp only [angle] at lo hi
  dsimp only [lower,upper]
  push_cast
  norm_num [D] at lo hi ⊢
  constructor <;> linarith only [id,lo,hi]

structure Initial where
  gate : Gate
  length : Nat
  path : Nat
  deriving Inhabited

def Initial.valid (s : Central.Classification.SeventeenCentral.SourceRods.Word) (c : Initial) :=
  let v:=c.gate.span
  let tariff:ℚ:=(c.gate.high:ℚ)/D
  let l:ℚ:=(c.length:ℚ)*Root.cap/2
  decide (c.gate.low=0 ∧ 0≤tariff ∧ tariff≤1/2 ∧ (v.k.val:ℚ)*H<1-tariff) &&
    (Exact.Interval.RationalTrig50.checkSinPi tariff ⟨l+1/10^12,1⟩ &&
      checkPath (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges s) ⟨v.i.val,v.stop.val,1,c.length⟩ c.path)

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.rods in
theorem initial_sound {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Dg : PhysicalDiagram d mark r}
    {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout Dg s} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (hr : 0≤r)
    (cap : r≤(Root.cap:ℝ)) (c : Initial) (paid : c.valid s=true) : c.gate.holds P.gaps := by
  obtain ⟨box,rest⟩:=Bool.and_eq_true_iff.mp paid
  obtain ⟨trig,path⟩:=Bool.and_eq_true_iff.mp rest
  obtain ⟨zero,bot,top,away⟩:=of_decide_eq_true box
  let v:=c.gate.span
  let t:=v.turn P.gaps
  let a:ℚ:=(c.gate.high:ℚ)/D
  have small:=(interval P.winds v.k.val v.i)
  change 0≤t ∧ t≤(v.k.val:ℝ)*(H:ℝ) at small
  have a0 : (0:ℝ) ≤ a := by
    have pos : 0 ≤ a := bot
    exact_mod_cast pos
  have a1 : (a:ℝ) ≤ 1/2 := by
    have hi : a ≤ 1/2 := top
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ) |>.mpr hi)
  have separated : t < 1 - (a:ℝ) := by
    have lt : (v.k.val : ℚ) * H < 1 - a := away
    exact small.2.trans_lt (by simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub, Rat.cast_one]
      using (Rat.cast_lt (K := ℝ) |>.mpr lt))
  have six := checkPath_sound (p := P.points) hr
    (fun uv h => P.bounds uv (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.mem_rodList (sheet := s) (uv := uv) |>.mp h)) path
  change length (vsub (P.points v.i.val) (P.points v.stop.val))≤(c.length:ℝ)*r at six
  have chord:=physical_chord P.winds v.k.val v.i
  change chordEnergy t=length (vsub (P.points v.i.val) (P.points v.stop.val))^2 at chord
  have dbl:chordEnergy t=4*(Real.sin (Real.pi*t))^2 := by
    rw [chordEnergy,show 2*Real.pi*t=2*(Real.pi*t) by ring,Real.cos_two_mul_eq_one_sub];ring
  have sp:0≤Real.sin (Real.pi*t):=Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le small.1)
    (by simpa using mul_le_mul_of_nonneg_left (by linarith only [separated,a0] : t≤1) Real.pi_pos.le)
  have ln:=length_nonneg (vsub (P.points v.i.val) (P.points v.stop.val))
  have lenEq:2*Real.sin (Real.pi*t)=length (vsub (P.points v.i.val) (P.points v.stop.val)):=by nlinarith only [dbl,chord,sp,ln]
  have sin:=(Exact.Interval.RationalTrig50.checkSinPi_sound trig).1
  change (((c.length:ℚ)*Root.cap/2+1/10^12:ℚ):ℝ)≤Real.sin (Real.pi*(a:ℝ)) at sin
  push_cast at sin
  have limit:=Geometry.FiniteComplex.FiniteRodArc.shortArc_of_sine (a:ℝ) t a0 a1 small.1 (by linarith only [separated,a0]) separated
    (by linarith only [lenEq,six,sin,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg c.length : (0:ℝ)≤c.length)])
  change (c.gate.low:ℝ)≤(D:ℝ)*t ∧ (D:ℝ)*t≤(c.gate.high:ℝ)
  rw [zero,Int.cast_zero]
  dsimp [a] at limit
  push_cast at limit
  change 0 ≤ (1000000 : ℝ) * t ∧ (1000000 : ℝ) * t ≤ (c.gate.high : ℝ)
  exact ⟨mul_nonneg (by norm_num) small.1, by linarith only [limit]⟩
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Tree
