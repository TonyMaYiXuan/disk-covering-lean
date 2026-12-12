module

public import DiskCovering.N30.Lower.B17.Ordered.Arcs.Realization
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
public import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.N30.Lower.B17.Ordered.Arcs.Realization
meta import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
meta import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ordered.Arcs
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open Geometry.Wheel.PolarChordDistance

def walk (es : List (Nat × Nat)) (v : Nat) : List Nat→Option Nat
  | [] => some v
  | i::is => do
    let e ← es[i]?
    if e.1=v then walk es e.2 is else if e.2=v then walk es e.1 is else none

private theorem walk_bound (key : Nat) (z : Site→Point) (hz : RatedRods key z)
    (is : List Nat) (u v : Nat) (h : walk ((DiskCovering.N30.Lower.B17.HighDegree.sourceEdges key).getD []) u is=some v) :
    length (vsub (z (lab u)) (z (lab v))) ≤ (is.length : ℝ)*(radius : ℝ) := by
  have rr : 0≤(radius : ℝ) := by norm_num [radius]
  induction is generalizing u v with
  | nil =>
    have he : u=v := Option.some.inj h
    subst v
    simp [vsub,length,sqNorm]
  | cons i is ih =>
    cases he : ((DiskCovering.N30.Lower.B17.HighDegree.sourceEdges key).getD [])[i]? with
    | none => simp [walk,he] at h
    | some e =>
      have hl := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le rr (hz e (List.mem_of_getElem? he))
      by_cases hu : e.1=u
      · simp [walk,he,hu] at h
        have hn:=ih _ _ h
        have ht:=length_vsub_triangle (z (lab u)) (z (lab e.2)) (z (lab v))
        rw [hu] at hl
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
        linarith
      · by_cases hv : e.2=u
        · simp [walk,he,hu,hv] at h
          have hn:=ih _ _ h
          have ht:=length_vsub_triangle (z (lab u)) (z (lab e.1)) (z (lab v))
          rw [hv,length_vsub_swap] at hl
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
          linarith
        · simp [walk,he,hu,hv] at h

structure Short where
  arc : Fin 136
  rods : List Nat
  gaps : List Nat
  deriving Repr

def Short.check (s : Short) (key : Nat) : Bool :=
  decide (s.rods.length=8 ∧ walk ((DiskCovering.N30.Lower.B17.HighDegree.sourceEdges key).getD []) (src s.arc).val s.rods =
    some (dst s.arc).val ∧
    follow gapLimits (src s.arc) s.gaps=some (dst s.arc,350000-wrap s.arc*1000000))

theorem sine_gate :
    Exact.Interval.RationalTrig50.checkSinPi (337280/1000000) ⟨8721580/10000000,8721582/10000000⟩=true := by
  native_decide

theorem short_sound (s : Short) (key : Nat) (h : s.check key=true)
    (z : Site→Point) (x : Anchor→ℝ) (hr : RatedRods key z) (hq : UnitLifts z x)
    (hgap : Allows gapLimits x) : (half s.arc 337280 false).Holds x := by
  obtain ⟨hlen,hpath,hwalk⟩ := of_decide_eq_true h
  let a:=s.arc
  have hd:=walk_bound key z hr s.rods (src a).val (dst a).val hpath
  rw [hlen] at hd
  have huv := follow_sound gapLimits x hgap _ _ _ _ hwalk
  have hcos : Real.cos (2*Real.pi*(x (dst a)-x (src a)+wrap a)) =
      Real.cos (2*Real.pi*x (dst a)-2*Real.pi*x (src a)) := by
    by_cases he : dst a<src a
    · rw [wrap,ite_eq_left he,Int.cast_one,show 2*Real.pi*(x (dst a)-x (src a)+1)=
        (2*Real.pi*x (dst a)-2*Real.pi*x (src a))+2*Real.pi by ring,Real.cos_add_two_pi]
    · rw [wrap,ite_eq_right he,Int.cast_zero,add_zero,mul_sub]
  by_contra hh
  have ht : 337280/1000000 ≤ x (dst a)-x (src a)+(wrap a : ℝ) := by
    unfold half Limit.Holds Limit.cost at hh
    norm_num [turn] at hh
    change _ ≤ x (dst s.arc)-x (src s.arc)+_ 
    linarith
  have hv : x (dst a)-x (src a)+(wrap a : ℝ) ≤ 350000/1000000 := by
    norm_num [turn] at huv
    change x (dst s.arc)-x (src s.arc)+_ ≤ _
    linarith
  have hsin := (Exact.Interval.RationalTrig50.checkSinPi_sound sine_gate).1
  have margin : 2*(4*(radius : ℝ))<
      2*1*Real.sin ((2*Real.pi*(337280/1000000))/2) := by
    rw [show 2*Real.pi*(337280/1000000)/2=Real.pi*(337280/1000000) by ring]
    norm_num [radius] at hsin ⊢
    linarith
  have harea := sqDist_gt_of_radial_sum (hq (src a)) (hq (dst a)) hcos
    (by norm_num [radius] : 0≤4*(radius : ℝ)) (by norm_num : (0:ℝ)≤1)
    (by norm_num) (show 0≤2*Real.pi*(337280/1000000) by positivity)
    (by linarith [Real.pi_pos])
    ⟨by nlinarith only [mul_le_mul_of_nonneg_left ht (show 0≤2*Real.pi by positivity)],
     by nlinarith only [mul_le_mul_of_nonneg_left hv (show 0≤2*Real.pi by positivity),Real.pi_pos]⟩ margin
  have hs : length (vsub (z (lab (src a).val)) (z (lab (dst a).val)))^2 =
      sqDist (z (lab (src a).val)) (z (lab (dst a).val)) := length_sq _
  have hm := pow_le_pow_left₀ (length_nonneg _) hd 2
  norm_num at hm
  nlinarith only [hm,harea,hs]

def path8 : List Short := [
  ⟨69,[3,40,42,88,90,51,50,12],[2,4,6,8,10]⟩,
  ⟨77,[19,64,66,103,105,75,74,28],[18,20,22,24,26]⟩,
  ⟨79,[23,70,72,106,108,81,80,32],[22,24,26,28,30]⟩,
  ⟨84,[33,34,36,85,87,45,44,8],[32,0,2,4,6]⟩]

def triangle8 : List Short := [
  ⟨69,[3,40,42,88,90,51,50,12],[2,4,6,8,10]⟩,
  ⟨74,[13,55,57,97,99,66,65,22],[12,14,16,18,20]⟩,
  ⟨79,[23,70,72,106,108,81,80,32],[22,24,26,28,30]⟩,
  ⟨84,[33,34,36,85,87,45,44,8],[32,0,2,4,6]⟩]

theorem verified_short_paths :
    path8.all (fun s => s.check pathKey)=true ∧ triangle8.all (fun s => s.check triangleKey)=true := by
  native_decide

private theorem extend_short (key : Nat) (ss : List Short) (bs : ss.all (fun s => s.check key)=true)
    (z : Site→Point) (x : Anchor→ℝ) (hr : RatedRods key z) (hq : UnitLifts z x)
    (hg : Allows gapLimits x) :
    Allows (gapLimits ++ ss.map (fun s => half s.arc 337280 false)) x := by
  intro e he
  rcases List.mem_append.mp he with hh|hh
  · exact hg e hh
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hh
    exact short_sound s key (List.all_eq_true.mp bs s hs) z x hr hq hg

theorem path_physical_exit (z : Site→Point) (x : Anchor→ℝ) (hr : RatedRods pathKey z)
    (hq : UnitLifts z x) (hg : Allows gapLimits x) : False :=
  path_exit z x hr hq (extend_short _ path8 verified_short_paths.1 z x hr hq hg)

theorem triangle_physical_exit (z : Site→Point) (x : Anchor→ℝ) (hr : RatedRods triangleKey z)
    (hq : UnitLifts z x) (hg : Allows gapLimits x) : False :=
  triangle_exit z x hr hq (extend_short _ triangle8 verified_short_paths.2 z x hr hq hg)

end DiskCovering.N30.Lower.B17.Ordered.Arcs
