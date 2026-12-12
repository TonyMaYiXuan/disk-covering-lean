module

public import DiskCovering.N30.Lower.B18.K10.Bare.Curves.Ledger
public import DiskCovering.N30.Lower.B18.K10.Bare.Protected
public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveDisk
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.OwnerWindows DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveData Four.B18Actual.FourCircle
open Planar.Phases.B18Actual.PhaseBounds Lenses.B18Actual.LensWindows Caps.B18Actual.CapRodPrice
open scoped BigOperators

def own (i : Nat) :=18+i%18
def rim (i : Nat) :=36+i%10
def faces (w : List Nat) : List (List Nat):=
  let k:=List.range 10
  let collar:=k.flatMap fun i=>(List.range (w.getD i 0)).map (fun t=>
    let p:=(w.take i).sum+t
    [rim i,own p,own (p+1)])
  let paired:=k.map fun i=>[rim i,own (w.take (i+1)).sum,rim (i+1)]
  let central:=k.map fun i=>[if i<5 then 46 else 47,rim i,rim (i+1)]
  (collar++paired++central++[[46,47,36],[47,46,41]]).mergeSort (·≤·)

def left (w : List Nat) (i : Nat) : Fin 18 :=Fin.ofNat 18 ((w.take i).sum+17)
def right (w : List Nat) (i : Nat) : Fin 18 :=Fin.ofNat 18 (w.take (i+1)).sum

def clip (w : List Nat) (M : Matrix) (i : Nat) :=
  let a:=left w i
  let b:=right w i
  tighten M a b (201251-unit*Lenses.B18Actual.LensWindows.seam a b)

def atPorts (w : List Nat) :=clip w (clip w (Lenses.B18Actual.LensWindows.closed (faces w)) 0) 5

def original (w : List Nat) (i : Nat) :=
  let fs:=faces w
  let a:=left w i
  let b:=right w i
  decide ((b-a).val≤7 ∧ rim i∈K8.B18Actual.EightPath.reaches fs a.val 3 ∧ rim i∈K8.B18Actual.EightPath.reaches fs b.val 3 ∧
    46∈K8.B18Actual.EightPath.reaches fs (rim i) 2 ∧ 47∈K8.B18Actual.EightPath.reaches fs (rim i) 2)

def payment (W : Chord→Nat) (M : Matrix) : Tree→Bool
  | .leaf ref beta flow=>DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLedger.approved M W ref beta flow
  | .fork i d t l r=>
    let a : Chord:=Fin.ofNat 153 ((d-1)*18+i)
    payment W (Planar.Phases.B18Actual.PhaseBounds.add M ⟨a,lower M a,t⟩) l &&
      payment W (Planar.Phases.B18Actual.PhaseBounds.add M ⟨a,t,upper M a⟩) r

def accepted (r : Row) :=
  let es:=Planar.Phases.B18Actual.PhaseRods.original (faces r.word) r.weights
  let tbl:=Planar.Phases.B18Actual.PhaseRods.conductTable es
  original r.word 0 && original r.word 5 && decide (K9.Shell.Unequal.B18Actual.NineUnequal.coeff es≤Planar.Phases.B18Actual.PhaseRods.unit) &&
    payment (fun a => tbl.getD a.val 0) (atPorts r.word) r.tree

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {w : List Nat}

theorem port (F : Frame V.rho (faces w)) (i : Nat) (ok : original w i=true)
    (h : length (F.measure.point (rim i))≤7*upperRadius-1) :
    (F.phase (right w i)-F.phase (left w i))*1000000≤
      ((201251-unit*Lenses.B18Actual.LensWindows.seam (left w i) (right w i):Int):ℝ):=by
  let a:=left w i
  let b:=right w i
  let s:=F.measure.point (rim i)
  obtain ⟨width,atLeft,atRight,_,_⟩:=of_decide_eq_true ok
  have originalRod (j : Fin 18) (on : rim i∈K8.B18Actual.EightPath.reaches (faces w) j.val 3) :
      sqDist s (boundaryPoint (F.phase j))≤(3*upperRadius)^2:=by
    have d:=K8.B18Actual.EightPath.distance F.measure V.radius_nonneg j.val 3 (rim i) on
    rw [F.pins] at d
    have eq:length (vsub (boundaryPoint (F.phase j)) s)^2=sqDist s (boundaryPoint (F.phase j)):=by
      rw [length_sq];dsimp [sqNorm,sqDist,vsub];ring
    rw [←eq]
    apply pow_le_pow_left₀ (length_nonneg _)
    norm_num at d
    linarith only [d,V.rho_lt.trans radius_lt_upperRadius]
  have y:F.phase b+(Lenses.B18Actual.LensWindows.seam a b:ℝ)-F.phase a=F.phase b-F.phase a+Lenses.B18Actual.LensWindows.seam a b:=by ring
  have ends:=Lenses.B18Actual.LensWindows.bounds F.phase F.positive F.maximum a b
  have small:(F.phase b-F.phase a+Lenses.B18Actual.LensWindows.seam a b)≤1/2:=by
    have widthR : ((b-a).val:ℝ)≤7:=by exact_mod_cast width
    norm_num [maxTurn] at ends
    linarith only [ends.2,widthR]
  have rightPoint : boundaryPoint (F.phase b+(Lenses.B18Actual.LensWindows.seam a b:ℝ))=boundaryPoint (F.phase b):=by
    by_cases h : b < a
    · simpa [Lenses.B18Actual.LensWindows.seam,Four.B18Actual.FourCircle.wrap,h] using seam_point (F.phase b) a b
    · simp [Lenses.B18Actual.LensWindows.seam,h]
  have cut:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareProtected.window (F.phase a) (F.phase b+(Lenses.B18Actual.LensWindows.seam a b:ℝ)) s h
    (originalRod a atLeft) (by rw [rightPoint];exact originalRod b atRight)
    (y.symm ▸ ends.1) (y.symm ▸ small)
  rw [y] at cut
  unfold DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareProtected.limit at cut
  change _≤((201251-unit*Lenses.B18Actual.LensWindows.seam a b:Int):ℝ)
  norm_num [unit] at cut ⊢
  linarith only [cut]

private theorem valid_of_frame_bounds {x : Fin 18 → ℝ} {M : Matrix}
    (h : ∀ a b : Fin 18, (x b - x a) * 1000000 ≤ (Exact.Root.IntegerDifferenceClosure.matrixGet Lenses.B18Actual.LensWindows.scale M a b : ℝ)) :
    valid x M := h

private theorem clip_sound {x : Fin 18 → ℝ} {w : List Nat} {M : Matrix} (hM : valid x M) (i : Nat)
    (hc : (x (right w i) - x (left w i)) * 1000000 ≤ ((201251 - unit * Lenses.B18Actual.LensWindows.seam (left w i) (right w i) : Int) : ℝ)) :
    valid x (clip w M i) :=
  tighten_sound x M hM (left w i) (right w i) (201251 - unit * Lenses.B18Actual.LensWindows.seam (left w i) (right w i)) hc

private theorem finish_disk {W : Chord → Nat} {x : Fin 18 → ℝ}
    (lowerPay : upperRadius^2<∑a : Chord,(DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLedger.weight W a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a))
    (upperPay : (∑a : Chord,(W a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a))≤(Planar.Phases.B18Actual.PhaseRods.unit:ℝ)*upperRadius^2) :
    False := by
  simp only [DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLedger.weight,Rat.cast_div,Rat.cast_natCast,div_mul_eq_mul_div,←Finset.sum_div] at lowerPay
  have hn : (0:ℝ)<Planar.Phases.B18Actual.PhaseRods.unit:=by norm_num [Planar.Phases.B18Actual.PhaseRods.unit]
  exact (not_lt_of_ge upperPay) (by simpa [mul_comm] using (lt_div_iff₀ hn).mp lowerPay)

theorem excludes (r : Row) (F : Frame V.rho (faces r.word)) (ok : accepted r=true)
    (port0 : length (F.measure.point (rim 0))≤7*upperRadius-1)
    (port5 : length (F.measure.point (rim 5))≤7*upperRadius-1) : False:=by
  let es:=Planar.Phases.B18Actual.PhaseRods.original (faces r.word) r.weights
  let W:=Planar.Phases.B18Actual.PhaseRods.conduct es
  obtain ⟨front,tree⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨ports,legal⟩:=Bool.and_eq_true_iff.mp front
  obtain ⟨one,two⟩:=Bool.and_eq_true_iff.mp ports
  have h0 : valid F.phase (Lenses.B18Actual.LensWindows.closed (faces r.word)) :=
    valid_of_frame_bounds (frame_bounds F)
  have s0 : valid F.phase (clip r.word (Lenses.B18Actual.LensWindows.closed (faces r.word)) 0) :=
    clip_sound h0 0 (port F 0 one port0)
  have start : valid F.phase (atPorts r.word) :=
    clip_sound s0 5 (port F 5 two port5)
  have payout (M : Matrix) (t : Tree) (inside : valid F.phase M) (paid : payment W M t=true) :
      upperRadius^2<∑a : Chord,(DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLedger.weight W a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time F.phase a):=by
    induction t generalizing M with
    | leaf g beta flow=>
      exact DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLedger.sound M W g beta flow paid _ inside F.positive (fun j=>(F.maximum j).trans
        (by norm_num [maxTurn,DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLedger.limit]))
    | fork i d t l r il ir=>
      let a : Chord:=Fin.ofNat 153 ((d-1)*18+i)
      obtain ⟨lk,rk⟩:=Bool.and_eq_true_iff.mp paid
      rcases cut_cases F.phase M inside a t with lo|hi
      · exact il _ (add_sound _ _ inside _ lo) lk
      · exact ir _ (add_sound _ _ inside _ hi) rk
  have lowerPay:=payout (atPorts r.word) r.tree start tree
  have upperPay:=Planar.Phases.B18Actual.PhaseRods.energy F r.weights (of_decide_eq_true legal) V.radius_nonneg
    (V.rho_lt.trans radius_lt_upperRadius).le
  exact finish_disk lowerPay upperPay
end
end DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveDisk
