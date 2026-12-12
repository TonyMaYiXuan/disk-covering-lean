module

public import DiskCovering.N28.Lower.B18.ShortChords

@[expose] public section

/-! Replace each rim edge by its two original outside-face rods. Any chain
of at most six edges closed by a common midpoint has zero winding. -/
namespace DiskCovering.N28.Lower.B16.LowDegree.WideChords
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.Radial (sqDist_swap)
open Classification.ActualCentral B18.ShortChords
open Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Geometry.Basic.VectorAngle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi
open Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralBarrier
open scoped BigOperators Classical
noncomputable section

structure Chain where
  shell : Nat → Point
  witness : Nat → Point
  shell_far : ∀ i, 1-3*upperRadius≤length (shell i)
  witness_far : ∀ i, 1-2*upperRadius≤length (witness i)
  left : ∀ i,sqDist (shell i) (witness i)≤upperRadius^2
  right : ∀ i,sqDist (shell (i+1)) (witness i)≤upperRadius^2

namespace Chain
variable (T : Chain)

def arc (a k : ℕ) := ∑ j ∈ Finset.range k,signedIncrement (T.shell (a+j)) (T.shell (a+j+1))
def path (a k : ℕ) := ∑ j ∈ Finset.range k,signedIncrement (T.witness (a+j)) (T.witness (a+j+1))

private theorem missed (j : ℕ) : upperRadius^2<sqNorm (T.shell j) :=
  outside (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (T.shell_far j))
private theorem positive (j : ℕ) : 0<length (T.witness j) :=
  lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (T.witness_far j)
private theorem split (j : ℕ) : signedIncrement (T.shell j) (T.witness j)+
    signedIncrement (T.witness j) (T.shell (j+1))=signedIncrement (T.shell j) (T.shell (j+1)) :=
  add_in_disk (b:=T.witness j) (outside (lt_of_lt_of_le
    (by norm_num [upperRadius,upperRadiusQ]) (T.witness_far j))) (T.left j)
    (by simp [sqDist]; positivity) (T.right j)
private theorem join (j : ℕ) : signedIncrement (T.witness j) (T.shell (j+1))+
    signedIncrement (T.shell (j+1)) (T.witness (j+1))=signedIncrement (T.witness j) (T.witness (j+1)) :=
  add_in_disk (b:=T.shell (j+1)) (T.missed _) (by rw [sqDist_swap]; exact T.right j)
    (by simp [sqDist]; positivity) (by rw [sqDist_swap]; exact T.left _)

private theorem unfolded (a t : ℕ) : T.arc a (t+1)=signedIncrement (T.shell a) (T.witness a)+
    T.path a t+signedIncrement (T.witness (a+t)) (T.shell (a+t+1)) := by
  induction t with
  | zero => simpa [arc,path] using (T.split a).symm
  | succ t ih =>
    have ha : T.arc a (t+1+1)=T.arc a (t+1)+signedIncrement (T.shell (a+t+1)) (T.shell (a+t+1+1)) := by
      simp only [arc,Finset.sum_range_succ,←Nat.add_assoc]
    have hp : T.path a (t+1)=T.path a t+signedIncrement (T.witness (a+t)) (T.witness (a+t+1)) :=
      Finset.sum_range_succ _ _
    simp only [←Nat.add_assoc] at ih ⊢
    rw [ha,ih,hp]
    linarith only [T.split (a+t+1),T.join (a+t)]

private theorem adjacent (j : ℕ) :
    |signedIncrement (T.witness j) (T.witness (j+1))|≤86/100 := by
  have bd := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (show sqDist (T.witness j) (T.shell (j+1))≤upperRadius^2 by rw [sqDist_swap]; exact T.right _)
    (show sqDist (T.witness (j+1)) (T.shell (j+1))≤upperRadius^2 by rw [sqDist_swap]; exact T.left _)
  exact (chord_angle (by norm_num [upperRadius,upperRadiusQ]) (T.witness_far _) (T.witness_far _) bd
    (by norm_num) (by linarith [Real.pi_gt_three]) chord_margin).trans (by norm_num)

private theorem endpoint {i : ℕ} {m : Point} (h : sqDist m (T.witness i)≤(2*upperRadius)^2) :
    |signedIncrement m (T.witness i)|≤99/100 ∧ |signedIncrement (T.witness i) m|≤99/100 :=
  small_cone (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [upperRadius,upperRadiusQ])
    (T.witness_far i) h (by norm_num) (by linarith [Real.pi_gt_three]) endpoint_margin

private theorem path_abs (a t : ℕ) : |T.path a t|≤(t:ℝ)*(86/100) := by
  calc
    _ ≤ ∑ j ∈ Finset.range t,|signedIncrement (T.witness (a+j)) (T.witness (a+j+1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range t,(86/100:ℝ) := Finset.sum_le_sum (fun j _ => T.adjacent (a+j))
    _ = _ := by simp [nsmul_eq_mul]

private theorem path_phase (a t : ℕ) :
    (T.path a t : Real.Angle)=phase (T.witness (a+t))-phase (T.witness a) := by
  induction t with
  | zero => simp [path]
  | succ t ih =>
    have hp : T.path a (t+1)=T.path a t+signedIncrement (T.witness (a+t)) (T.witness (a+t+1)) :=
      Finset.sum_range_succ _ _
    rw [hp,Real.Angle.coe_add,ih,coe_inc (T.positive _) (T.positive _)]
    rw [←Nat.add_assoc]
    abel

private theorem midpoint_pos {m : Point} {j : ℕ} (hm : sqDist m (T.shell j)≤upperRadius^2) :
    0<length m := Geometry.Rod.AngularWitness.endpoint_length_pos (by norm_num [upperRadius,upperRadiusQ])
      (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (T.shell_far j)) hm

theorem back {m : Point} {j : ℕ} (hm : sqDist m (T.shell j)≤upperRadius^2) :
    signedIncrement m (T.shell j)+signedIncrement (T.shell j) m=0 := by
  have h:=add_in_disk (x:=m) (y:=T.shell j) (z:=m) (b:=T.shell j) (T.missed j)
    hm (by simp [sqDist]; positivity) hm
  simpa [signedIncrement,div_self (pointComplex_ne_zero_of_length_pos (T.midpoint_pos hm))] using h

theorem closed (a t : ℕ) (ht : t≤5) {m : Point} (h0 : sqDist m (T.shell a)≤upperRadius^2)
    (h1 : sqDist m (T.shell (a+t+1))≤upperRadius^2) :
    signedIncrement m (T.shell a)+T.arc a (t+1)+signedIncrement (T.shell (a+t+1)) m=0 := by
  have pos := T.midpoint_pos h0
  have hl:=Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le h0
    (show sqDist (T.witness a) (T.shell a)≤upperRadius^2 by rw [sqDist_swap]; exact T.left _)
  have hr:=Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le h1
    (show sqDist (T.witness (a+t)) (T.shell (a+t+1))≤upperRadius^2 by rw [sqDist_swap]; exact T.right _)
  have l:=abs_le.mp ((T.endpoint (i:=a) (m:=m) (by nlinarith only [hl])).1)
  have r:=abs_le.mp ((T.endpoint (i:=a+t) (m:=m) (by nlinarith only [hr])).2)
  have mid:=abs_le.mp (T.path_abs a t)
  have h5 : (t:ℝ)≤5 := by exact_mod_cast ht
  have zero : signedIncrement m (T.witness a)+T.path a t+signedIncrement (T.witness (a+t)) m=0 := by
    apply angle_zero_of_abs_lt_two_pi
    · rw [Real.Angle.coe_add,Real.Angle.coe_add,coe_inc pos (T.positive _),T.path_phase,
        coe_inc (T.positive _) pos]
      abel
    · rw [abs_lt]
      constructor <;> linarith only [l.1,l.2,r.1,r.2,mid.1,mid.2,h5,Real.pi_gt_d2]
  have l' := add_in_disk (x:=m) (y:=T.shell a) (z:=T.witness a) (b:=T.shell a)
    (T.missed _) h0 (by simp [sqDist]; positivity) (by rw [sqDist_swap]; exact T.left _)
  have r' := add_in_disk (x:=T.witness (a+t)) (y:=T.shell (a+t+1)) (z:=m) (b:=T.shell (a+t+1))
    (T.missed _) (by rw [sqDist_swap]; exact T.right _) (by simp [sqDist]; positivity) h1
  linarith only [T.unfolded a t,l',r',zero]

theorem no_chord (n k : ℕ) (hk : 0<k) (ht : k<n) (hs : k≤6) (hl : n-k≤6)
    (period : T.shell n=T.shell 0) (wind : T.arc 0 n=2*Real.pi) :
    4*upperRadius^2<sqDist (T.shell 0) (T.shell k) := by
  by_contra! hd
  let m := Geometry.Circle.CirclePairInnerPoint.midpoint (T.shell 0) (T.shell k)
  obtain ⟨u,v⟩:=Geometry.Circle.CirclePairInnerPoint.midpoint_distance (T.shell 0) (T.shell k)
  have h0 : sqDist m (T.shell 0)≤upperRadius^2 := by dsimp [m]; linarith only [hd,u]
  have h1 : sqDist m (T.shell k)≤upperRadius^2 := by dsimp [m]; linarith only [hd,v]
  have h2 : sqDist m (T.shell n)≤upperRadius^2 := by rwa [period]
  have C0 := T.closed 0 (k-1) (by omega) h0 (m:=m) (by rw [show 0+(k-1)+1=k by omega]; exact h1)
  have C1 := T.closed k (n-k-1) (by omega) h1 (m:=m) (by rw [show k+(n-k-1)+1=n by omega]; exact h2)
  rw [show 0+(k-1)+1=k by omega,show k-1+1=k by omega] at C0
  rw [show k+(n-k-1)+1=n by omega,show n-k-1+1=n-k by omega,period] at C1
  have sum : T.arc 0 n=T.arc 0 k+T.arc k (n-k) := by
    simpa only [arc,zero_add,Nat.add_sub_of_le ht.le] using
      (Finset.sum_range_add (fun i=>signedIncrement (T.shell i) (T.shell (i+1))) k (n-k))
  linarith only [T.back h0,T.back h1,C0,C1,wind,sum,Real.pi_pos]
end Chain

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}

def index (A : Frame d σ C) (b : Fin A.rim.size) (t : ℕ) : Fin A.rim.size :=
  ⟨(b.val+t)%A.rim.size,Nat.mod_lt _ (by have:=A.eight; omega)⟩

private theorem next (A : Frame d σ C) (b : Fin A.rim.size) (t : ℕ) :
    index A b (t+1)=finRotate A.rim.size (index A b t) := by
  apply Fin.ext
  simp only [index,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Nat.mod_add_mod,Nat.add_assoc]

def original (A : Frame d σ C) (b : Fin A.rim.size) (hn : NormalizedCover d upperRadius) : Chain where
  shell t := d (A.rim.vertex (index A b t))
  witness t := (A.rim.outsideFace (index A b t)).witness
  shell_far t := Geometry.CentralPatch.CentralBarrier.shell_far hn.covering (Finset.mem_inter.mp (A.rim.vertex_mem _)).2
  witness_far t := by
    have h:=Classification.ActualCentral.witness_far A hn (index A b t)
    have o:=Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary (A.supportOwner (index A b t)))
    linarith
  left t := Classification.ActualCentral.leg A hn _ _ (by rw [A.rim.outside_vertices]; simp)
  right t := Classification.ActualCentral.leg A hn _ _ (by rw [next,A.rim.outside_vertices]; simp)

private theorem periodic (A : Frame d σ C) (b : Fin A.rim.size) (hn : NormalizedCover d upperRadius) :
    (original A b hn).shell A.rim.size=(original A b hn).shell 0 := by
  change d (A.rim.vertex (index A b A.rim.size))=d (A.rim.vertex (index A b 0))
  apply congrArg (fun j=>d (A.rim.vertex j))
  apply Fin.ext
  simp [index]

private theorem winding (A : Frame d σ C) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (b : Fin A.rim.size) : (original A b hn).arc 0 A.rim.size=2*Real.pi := by
  let T:=original A b hn
  let : NeZero A.rim.size := ⟨by have:=A.eight; omega⟩
  let e:=Equiv.addLeft b
  have atFin (i : Fin A.rim.size) : index A b i.val=e i := by rfl
  let f (i : Fin A.rim.size) := Geometry.Basic.SignedAngle.turn (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate A.rim.size i)))
  have W : T.arc 0 A.rim.size=2*Real.pi := by
    let g (t : ℕ):=signedIncrement (T.shell t) (T.shell (t+1))
    change (∑ i ∈ Finset.range A.rim.size,signedIncrement (T.shell (0+i)) (T.shell (0+i+1)))=_
    simp only [zero_add]
    change (∑ i ∈ Finset.range A.rim.size,g i)=_
    rw [←Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ i : Fin A.rim.size,(2*Real.pi)*f (e i) := by
        apply Finset.sum_congr rfl
        intro i _
        change signedIncrement (d (A.rim.vertex (index A b i.val))) (d (A.rim.vertex (index A b (i.val+1))))=_
        rw [next,atFin,←signed_value_eq_increment (Classification.ActualCentral.shell_pos A hn _) (Classification.ActualCentral.shell_pos A hn _)]
        dsimp [f,Geometry.Basic.SignedAngle.turn]; field_simp [Real.pi_ne_zero]
      _ = _ := by rw [←Finset.mul_sum,Equiv.sum_comp e f,A.shell_turn_one hu,mul_one]
  exact W

/-- With ten rim labels this excludes spans 4, 5 and 6. With eleven it
excludes spans 5 and 6. Both orientations are already included. -/
theorem actual (A : Frame d σ C) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (b : Fin A.rim.size) (k : ℕ) (hk : 0<k) (ht : k<A.rim.size) (hs : k≤6)
    (hl : A.rim.size-k≤6) : ¬ VoronoiAdjacent d (A.rim.vertex b) (A.rim.vertex (index A b k)) := by
  let T:=original A b hn
  have iz : index A b 0=b := Fin.ext (by simp [index,Nat.mod_eq_of_lt b.isLt])
  have pe:=periodic A b hn
  have W:=winding A hu hn b
  have bd:=T.no_chord A.rim.size k hk ht hs hl pe W
  rintro ⟨_,y,l,r⟩
  have h:=Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (show sqDist (d (A.rim.vertex b)) y≤upperRadius^2 by rw [sqDist_swap]; exact cell_distance_le hn.covering l)
    (show sqDist (d (A.rim.vertex (index A b k))) y≤upperRadius^2 by rw [sqDist_swap]; exact cell_distance_le hn.covering r)
  change 4*upperRadius^2<sqDist (d (A.rim.vertex (index A b 0))) (d (A.rim.vertex (index A b k))) at bd
  rw [iz] at bd
  exact (not_lt_of_ge h) bd

/-- A common Voronoi-face witness cannot close three arcs each of length at
most six. In particular every original all-shell face of the eleven-cycle is
contained in a contiguous chain of four shell edges. -/
theorem no_triangle (A : Frame d σ C) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (b : Fin A.rim.size) (a c : ℕ) (ha : 0<a) (hc : a<c) (hnc : c<A.rim.size)
    (h1 : a≤6) (h2 : c-a≤6) (h3 : A.rim.size-c≤6) (f : VoronoiFace d)
    (hb : A.rim.vertex b∈f.val) (hba : A.rim.vertex (index A b a)∈f.val)
    (hbc : A.rim.vertex (index A b c)∈f.val) : False := by
  let T:=original A b hn
  let n:=A.rim.size
  let m:=f.witness
  have iz : index A b 0=b := Fin.ext (by simp [index,Nat.mod_eq_of_lt b.isLt])
  have leg {x : Fin 28} (hx : x∈f.val) : sqDist m (d x)≤upperRadius^2 :=
    cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear _ hx)
  have start : sqDist m (T.shell 0)≤upperRadius^2 := by
    change sqDist m (d (A.rim.vertex (index A b 0)))≤_
    rw [iz]; exact leg hb
  have middle : sqDist m (T.shell a)≤upperRadius^2 := leg hba
  have last : sqDist m (T.shell c)≤upperRadius^2 := leg hbc
  have period : T.shell n=T.shell 0:=periodic A b hn
  have wind : T.arc 0 n=2*Real.pi:=winding A hu hn b
  have w (x y : ℕ) (lt : x<y) (short : y-x≤6) (l : sqDist m (T.shell x)≤upperRadius^2)
      (r : sqDist m (T.shell y)≤upperRadius^2) :
      signedIncrement m (T.shell x)+T.arc x (y-x)+signedIncrement (T.shell y) m=0 := by
    have h:=T.closed x (y-x-1) (by omega) l (m:=m) (by simpa only [show x+(y-x-1)+1=y by omega] using r)
    simpa only [show x+(y-x-1)+1=y by omega,show y-x-1+1=y-x by omega] using h
  have w0:=w 0 a ha (by simpa using h1) start middle
  have w1:=w a c hc h2 middle last
  have w2:=w c n hnc h3 last (by rwa [period])
  rw [period] at w2
  simp only [Nat.sub_zero] at w0
  have add (x y : ℕ) (h : x≤y) : T.arc 0 y=T.arc 0 x+T.arc x (y-x) := by
    simpa only [Chain.arc,zero_add,Nat.add_sub_of_le h] using
      (Finset.sum_range_add (fun i=>signedIncrement (T.shell i) (T.shell (i+1))) x (y-x))
  linarith only [w0,w1,w2,wind,add a c hc.le,add c n hnc.le,T.back start,T.back middle,T.back last,Real.pi_pos]

end
end DiskCovering.N28.Lower.B16.LowDegree.WideChords
