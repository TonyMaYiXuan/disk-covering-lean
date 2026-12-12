module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Pool.Part02
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Frame
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Bundle00

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.PathCycle.Physical
open DiskCovering.N27.Root (upperRadius)

def pool : Array Route := (Pool.PoolGroup00.packed000.val.rows ++ Pool.PoolGroup00.packed001.val.rows ++ Pool.PoolGroup00.packed002.val.rows ++ Pool.PoolGroup00.packed003.val.rows ++ Pool.PoolGroup00.packed004.val.rows ++ Pool.PoolGroup00.packed005.val.rows ++ Pool.PoolGroup00.packed006.val.rows ++ Pool.PoolGroup00.packed007.val.rows ++ Pool.PoolGroup00.packed008.val.rows ++ Pool.PoolGroup00.packed009.val.rows ++ Pool.PoolGroup00.packed010.val.rows ++ Pool.PoolGroup00.packed011.val.rows ++ Pool.PoolGroup01.packed012.val.rows ++ Pool.PoolGroup01.packed013.val.rows ++ Pool.PoolGroup01.packed014.val.rows ++ Pool.PoolGroup01.packed015.val.rows ++ Pool.PoolGroup01.packed016.val.rows ++ Pool.PoolGroup01.packed017.val.rows ++ Pool.PoolGroup01.packed018.val.rows ++ Pool.PoolGroup01.packed019.val.rows ++ Pool.PoolGroup01.packed020.val.rows ++ Pool.PoolGroup01.packed021.val.rows ++ Pool.PoolGroup01.packed022.val.rows ++ Pool.PoolGroup01.packed023.val.rows ++ Pool.PoolGroup02.packed024.val.rows ++ Pool.PoolGroup02.packed025.val.rows ++ Pool.PoolGroup02.packed026.val.rows ++ Pool.PoolGroup02.packed027.val.rows ++ Pool.PoolGroup02.packed028.val.rows ++ Pool.PoolGroup02.packed029.val.rows ++ Pool.PoolGroup02.packed030.val.rows ++ Pool.PoolGroup02.packed031.val.rows ++ Pool.PoolGroup02.packed032.val.rows ++ Pool.PoolGroup02.packed033.val.rows ++ Pool.PoolGroup02.packed034.val.rows ++ Pool.PoolGroup02.packed035.val.rows ++ Pool.PoolGroup03.packed036.val.rows ++ Pool.PoolGroup03.packed037.val.rows ++ Pool.PoolGroup03.packed038.val.rows ++ Pool.PoolGroup03.packed039.val.rows ++ Pool.PoolGroup03.packed040.val.rows ++ Pool.PoolGroup03.packed041.val.rows ++ Pool.PoolGroup03.packed042.val.rows ++ Pool.PoolGroup03.packed043.val.rows ++ Pool.PoolGroup03.packed044.val.rows ++ Pool.PoolGroup03.packed045.val.rows ++ Pool.PoolGroup03.packed046.val.rows ++ Pool.PoolGroup04.packed047.val.rows ++ Pool.PoolGroup04.packed048.val.rows ++ Pool.PoolGroup04.packed049.val.rows ++ Pool.PoolGroup04.packed050.val.rows ++ Pool.PoolGroup04.packed051.val.rows ++ Pool.PoolGroup04.packed052.val.rows ++ Pool.PoolGroup04.packed053.val.rows ++ Pool.PoolGroup04.packed054.val.rows ++ Pool.PoolGroup04.packed055.val.rows ++ Pool.PoolGroup04.packed056.val.rows ++ Pool.PoolGroup04.packed057.val.rows ++ Pool.PoolGroup05.packed058.val.rows ++ Pool.PoolGroup05.packed059.val.rows ++ Pool.PoolGroup05.packed060.val.rows ++ Pool.PoolGroup05.packed061.val.rows ++ Pool.PoolGroup05.packed062.val.rows ++ Pool.PoolGroup05.packed063.val.rows ++ Pool.PoolGroup05.packed064.val.rows ++ Pool.PoolGroup05.packed065.val.rows ++ Pool.PoolGroup05.packed066.val.rows ++ Pool.PoolGroup05.packed067.val.rows ++ Pool.PoolGroup05.packed068.val.rows).toArray

end DiskCovering.N27.Lower.B17.Posterior.PathCycle.Physical
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.PathCycle
open DiskCovering.Geometry.Basic (length sqNorm vsub)

open DiskCovering.N27.Lower.Residual Residual.SourcePathDomain Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance
open Residual.PhaseClosure Residual.PhaseClosure.B17PrefixTransport Residual.PhaseClosure.JointPathExclusion

theorem chain_distance {m : Nat} {r : ℝ} {turn : Anchor → ℝ} {c : Center → Point}
    (hf : metricFacts m r turn c) (a : Center) (rest : List Center) (ht : chainTest m a rest=true) :
    xx (c a) (c (last a rest)) ≤ (rest.length : ℝ)*(2*r) := by
  induction rest generalizing a with
  | nil => simp [last,xx,length,sqNorm,vsub]
  | cons h t ih =>
    have hh := Bool.and_eq_true_iff.mp ht
    have ha := hf.2.2.2 a h hh.1
    have hb := ih h hh.2
    have hc := triangle (c a) (c h) (c (last h t))
    simp only [last,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem Route.holds (p : Route) {m : Nat} {r : ℝ} {turn : Anchor → ℝ} {c : Center → Point}
    (hf : metricFacts m r turn c) (hp : p.check m=true) :
    (upperEdge p.left p.right (radianPathCap p.capIndex)).Holds turn := by
  have both := Bool.and_eq_true_iff.mp hp
  have honest : p.rest.length ≤ 3 ∧ endpoint p.left p.first ∧ endpoint p.right (last p.first p.rest) ∧
      (Residual.SourcePathDomain.Cyclic.steps p.left p.right : ℚ)*radianGapCap<circumferenceLower-radianPathCap p.capIndex :=
    of_decide_eq_true both.1
  apply upperEdge_holds
  apply span_of_chord _ _ _ honest.2.2.2 turn hf.2.1
  let a := unitPoint (2*Real.pi*turn p.left)
  let b := unitPoint (2*Real.pi*turn p.right)
  let z := last p.first p.rest
  have h0 : xx a (c p.first) ≤ r := hf.2.2.1 _ _ honest.2.1
  have h1 : xx (c z) b ≤ r := by rw [xx_symm]; exact hf.2.2.1 _ _ honest.2.2.1
  have hc := chain_distance hf p.first p.rest both.2
  have k := triangle a (c p.first) b
  have l := triangle (c p.first) (c z) b
  have n : p.capIndex.val=p.rest.length := Nat.min_eq_right honest.1
  have bound := mul_le_mul_of_nonneg_left hf.1.2 (show 0≤((p.rest.length:ℝ)+1) by positivity)
  change xx a b ≤ 2*(((p.capIndex.val+1 : ℕ) : ℝ)*DiskCovering.N27.Root.upperRadius)
  rw [n,Nat.cast_add,Nat.cast_one]
  change xx (c p.first) (c z) ≤ (p.rest.length:ℝ)*(2*r) at hc
  nlinarith

theorem Step.holds {m : Nat} {r : ℝ} {turn : Anchor → ℝ} {c : Center → Point}
    (hf : metricFacts m r turn c) {s : Step} (hs : s.check m=true) : s.row.Holds turn := by
  cases s with
  | path p => exact p.holds hf hs
  | gap i =>
    apply upperEdge_holds
    exact (mul_le_mul_of_nonneg_left (hf.2.1 i).2 (show 0≤2*Real.pi by positivity)).trans Residual.PhaseClosure.B16WordFarkas.radian_gap_cap
  | order i =>
    have hgap := mul_nonneg (show 0≤2*Real.pi by positivity) (hf.2.1 i).1
    have hc := Residual.PhaseClosure.B16WordFarkas.circumference_bounds.2
    change 2*Real.pi*(turn i-turn (Residual.SourcePathDomain.Cyclic.next i)) ≤
      ((if (Residual.SourcePathDomain.Cyclic.next i).val < i.val then Residual.PhaseClosure.B16WordFarkas.circumferenceUpper else 0 : ℚ) : ℝ)
    by_cases hi : (Residual.SourcePathDomain.Cyclic.next i).val < i.val
    · simp only [forwardSpan,wrap,hi,ite_true,Rat.cast_one] at hgap
      simp only [hi,ite_true]
      linarith
    · simp only [forwardSpan,wrap,hi,ite_false,Rat.cast_zero,add_zero] at hgap
      simp only [hi,ite_false,Rat.cast_zero]
      linarith

theorem walk_bound {m : Nat} {r : ℝ} {turn : Anchor → ℝ} {c : Center → Point}
    (hf : metricFacts m r turn c) (u v : Anchor) (ss : List Step) (hw : walk m u v ss=true) :
    2*Real.pi*(turn v-turn u) ≤ (pay ss : ℝ) := by
  induction ss generalizing u with
  | nil =>
    have h : u=v := of_decide_eq_true hw
    simp [h,pay]
  | cons s t ih =>
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hw
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
    have he : u=s.row.source := of_decide_eq_true ha
    have hx := s.holds hf hb
    have hy := ih s.row.target ht
    change 2*Real.pi*(turn s.row.target-turn s.row.source) ≤ (s.row.upper:ℝ) at hx
    rw [he,pay,Rat.cast_add]
    linarith

theorem packet_excludes (ss : List Step) (ok : certified ss=true) :
    Residual.PhaseClosure.FiniteDispatch.Excluded (Residual.PhaseClosure.FiniteExitBank.target 16 (needed ss)) := by
  intro R C count l actual outer ro rel I
  obtain ⟨turn,c,h⟩ := frame_facts C count actual outer ro (needed ss) rel I
  cases ss with
  | nil => simp [certified] at ok
  | cons s t =>
    obtain ⟨hw,hb⟩ := Bool.and_eq_true_iff.mp ok
    have payneg : pay (s::t)<0 := of_decide_eq_true hb
    have hh := walk_bound h s.row.source s.row.source (s::t) hw
    have neg : (pay (s::t):ℝ)<0 := by exact_mod_cast payneg
    simp only [sub_self,mul_zero] at hh
    exact (not_lt_of_ge hh) neg

end DiskCovering.N27.Lower.B17.Posterior.PathCycle
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.PathCycle
open DiskCovering.Geometry.Basic (length)

open Residual.PhaseClosure Residual.PhaseClosure.CompactSourcesCodec

def entry {pool : Array Route} {text : String} {n : Nat}
    (b : DiskCovering.Exact.Certificate.IndexedBlocks.DecodedBlock (decodeRows pool)) (_hc : b.code=text)
    (count : b.rows.length=n) (sound : b.rows.all certified=true) (i : Fin n) : Residual.PhaseClosure.FiniteExitBank.Entry 16 :=
  let q := b.rows.get ⟨i.val,by rw [count]; exact i.isLt⟩
  ⟨needed q,packet_excludes q (List.all_eq_true.mp sound _ (List.get_mem _ _))⟩

end DiskCovering.N27.Lower.B17.Posterior.PathCycle
end
