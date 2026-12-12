module

public import DiskCovering.N26.Lower.B16.Uniform.Uncapped
meta import DiskCovering.N26.Lower.B16.Uniform.Uncapped

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length)
open Uniform.Residual.B16Uniform Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral
open DiskCovering.N26.Lower.Candidate Candidate.Response DiskCovering.Geometry.UnitDiskVoronoi Exact.Certificate.CompactStream
open scoped Classical BigOperators

def ringFaces (positions : List Anchor) : List (Finset Center) :=
  (List.range positions.length).map fun i =>
    let k := positions.length
    Classification.Uniform.triple (positions.getD i 0).val (16+(i+k-1)%k) (16+i)

structure Row where
  positions : List Anchor
  chord : Bool
  terms : List (Nat × Paid)

def Row.price (r : Row) : ℚ := if r.chord then 11/20 else 0
def Row.floor (r : Row) : ℚ := if r.chord then 849/250 else 15137/5000
def Row.packet (r : Row) : Uniform.Residual.B16Uniform.Packet := ⟨ringFaces r.positions,r.terms⟩

def Row.check (r : Row) : Bool :=
  r.terms.all (fun t => cornerOK r.packet t.2) &&
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check source 100000 r.price r.floor r.packet.charges

def readRow : Reader Row := fun s => do
  let (positions,s) ← readList (DiskCovering.N26.Lower.Residual.index 16) s
  let (chord,s) ← readNat s
  let (terms,s) ← readList readPaid s
  guard (chord≤1)
  return (⟨positions,chord==1,terms⟩,s)

def rows (src : Payload) := (parse src (readList readRow)).getD []
def checked (src : Payload) : Bool :=
  match parse src (readList readRow) with | none => false | some l => l.all Row.check

private theorem packed_sine :
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn Candidate.Response.cap (456288816604368/1000000000000000) 1=true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (1-13*Candidate.Response.cap) (123210643279430/1000000000000000) 1=true := by native_decide

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}

theorem circle_lower_tight {fs : List (Finset Center)} (T : RealizationOf D fs) (cap : R≤workingUpper) :
    (30274826:ℝ)/10000000≤∑ i,cross (q T i) (q T (finRotate 16 i))/2 := by
  rw [anchor_sum T (fun a b => cross a b/2)]
  have ar := pin_area D
  unfold Energy.Analytic.CircleAnchorArea.area at ar
  let g : ℝ := 2*Real.pi*(Candidate.Response.cap:ℝ)
  have hg₀ : 0≤g := by dsimp [g,Candidate.Response.cap]; positivity
  have hg₁ : g≤Real.pi := by dsimp [g,Candidate.Response.cap]; norm_num; linarith [Real.pi_pos]
  have hb (i : Fin D.B) : 0≤2*D.halfArc i ∧ 2*D.halfArc i≤g := by
    refine ⟨by linarith [D.halfArc_pos i],?_⟩
    rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
    have h := Classification.CandidateMap.physical_step_bound D cap i
    dsimp [g]; nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have full : ∑ i,2*D.halfArc i=2*Real.pi := by rw [←Finset.mul_sum,D.halfArc_sum]
  have h := Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave (fun i : Fin D.B => 2*D.halfArc i) 13 hg₀ hg₁ hb full
    (by dsimp [g,Candidate.Response.cap]; norm_num; linarith [Real.pi_pos])
    (by dsimp [g,Candidate.Response.cap]; norm_num; linarith [Real.pi_pos])
  have sc := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ packed_sine.1).1
  have sr := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ packed_sine.2).1
  have phase : 2*Real.pi-((13:ℕ):ℝ)*g=2*Real.pi*(1-13*(Candidate.Response.cap:ℝ)) := by
    dsimp only [g]
    norm_num
    ring
  rw [phase] at h
  norm_num [g,Candidate.Response.cap] at sr sc h
  ring_nf at sr sc h ar
  simp only [←Finset.sum_div]
  linarith only [h,sc,sr,ar]

theorem circle_lower {fs : List (Finset Center)} (T : RealizationOf D fs) (cap : R≤workingUpper) :
    (15137:ℝ)/5000≤∑ i,cross (q T i) (q T (finRotate 16 i))/2 :=
  le_trans (by norm_num) (circle_lower_tight T cap)

theorem row_excludes (r : Row) (ok : r.check=true) (T : RealizationOf D (ringFaces r.positions))
    (cap : R≤workingUpper) : False := by
  obtain ⟨corners,psd⟩ := Bool.and_eq_true_iff.mp ok
  let p := r.packet
  have hf : present p (ringFaces r.positions)=true := by
    exact List.all_eq_true.mpr (fun f h => decide_eq_true h)
  apply DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.sound source 100000 r.price r.floor p.charges psd (placement T p)
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact charge_valid T p a.2 (List.all_eq_true.mp corners _ ha) hf cap
  · cases h : r.chord
    · simpa only [source,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum,cycleEdges,List.map_ofFn,List.sum_ofFn,
        Function.comp_apply,at_pin,Row.price,Row.floor,h,Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,zero_mul,zero_div,add_zero]
        using circle_lower T cap
    · simpa only [source,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum,cycleEdges,List.map_ofFn,List.sum_ofFn,
        Function.comp_apply,at_pin,Row.price,Row.floor,h,ite_true,Rat.cast_div,Rat.cast_ofNat] using lower T cap

theorem block_sound (src : Payload) (ok : checked src=true) (r : Row) (member : r∈rows src)
    (T : RealizationOf D (ringFaces r.positions)) (cap : R≤workingUpper) : False := by
  cases h : parse src (readList readRow) with
  | none => simp [checked,h] at ok
  | some list =>
    have all : list.all Row.check=true := by simpa [checked,h] using ok
    have hr : r∈list := by simpa [rows,h] using member
    exact row_excludes r (List.all_eq_true.mp all _ hr) T cap

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
