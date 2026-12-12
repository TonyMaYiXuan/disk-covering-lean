module

public import DiskCovering.N25.Lower.Geometry.ProjectedNeighborCount
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
meta import DiskCovering.N25.Lower.Geometry.ProjectedNeighborCount
meta import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

/-!
Nine exact circle witnesses force five labels outside an outer vertex's
neighbor set.  The two cones are obtained from actual Euclidean distances:
the original center lies near the outer center, and its radial projection
covers a unit-circle point.  No adjacency is asserted after projection.
-/

namespace DiskCovering.N25.Lower.Geometry.OuterNeighborCount
open DiskCovering.Geometry.Basic (Rotation cross dot length length_nonneg length_sq radialProjection sqDist_eq sqNorm sqNorm_scale vsmul)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

abbrev Sample := Fin 9
def turn (i : Sample) : ℚ := (49+19*(i.val : ℚ))/250
def far (i j : Sample) : Prop :=
  2≤(i.val : ℤ)-j.val ∨ 2≤(j.val : ℤ)-i.val
instance (i j : Sample) : Decidable (far i j) := by unfold far; infer_instance

def check : Bool :=
  (List.finRange 9).all (fun i => Exact.Interval.RationalTrig.checkCosTurn (turn i) (-1001/1000) (1/3)) &&
  (List.finRange 9).all (fun i => (List.finRange 9).all (fun j =>
    if far i j then Exact.Interval.RationalTrig.checkCosTurn |turn i-turn j| (-1) (579/1000)
    else true))

theorem actual_check : check=true := by native_decide

def point (i : Sample) : Point := boundaryPoint (turn i : ℝ)

theorem point_unit (i : Sample) : sqNorm (point i)=1 := boundaryPoint_sqNorm _

theorem point_first_le (i : Sample) : (point i).1≤(1/3 : ℝ) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp actual_check).1 i (by simp)
  simpa [point, boundaryPoint] using (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ h).2

theorem three_have_far (i j k : Sample) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    far i j ∨ far i k ∨ far j k := by
  have h : ∀ i j k : Sample, i≠j → i≠k → j≠k →
      far i j ∨ far i k ∨ far j k := by decide +kernel
  exact h i j k hij hik hjk

theorem far_distance {i j : Sample} (hij : far i j) :
    (421/500 : ℝ)≤sqDist (point i) (point j) := by
  have hi := List.all_eq_true.mp (Bool.and_eq_true_iff.mp actual_check).2 i (by simp)
  have hj := List.all_eq_true.mp hi j (by simp)
  have hc : Exact.Interval.RationalTrig.checkCosTurn |turn i-turn j| (-1) (579/1000)=true := by
    simpa only [ite_eq_left hij] using hj
  have hb := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc).2
  have he : 2*Real.pi*|((turn i : ℝ)-(turn j : ℝ))|=
      |2*Real.pi*((turn i : ℝ)-(turn j : ℝ))| := by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
  push_cast at hb
  rw [he,Real.cos_abs] at hb
  unfold point
  rw [sqDist_eq,boundaryPoint_sqNorm,boundaryPoint_sqNorm,boundaryPoint_dot]
  linarith

/-- The first cone comes from a ball whose radius is at most .63 times
its distance from the origin.  The .77 margin is rational and strict. -/
theorem axis_direction {u : Point} {d t : ℝ} (hu : sqNorm u=1)
    (hd : 0<d) (ht : 0<t)
    (hnear : sqDist (vsmul t u) (d,0)≤((63/100)*d)^2) :
    (77/100 : ℝ)≤u.1 ∧ |u.2|≤63/100 := by
  have hunit : u.1^2+u.2^2=1 := hu
  have hid : sqDist (vsmul t u) (d,0)=
      (t-d*u.1)^2+d^2*u.2^2 := by
    dsimp [sqDist,vsmul]
    nlinarith [congrArg (fun z : ℝ => t^2*z) hunit]
  have hu2 : u.2^2≤(63/100 : ℝ)^2 := by
    by_contra! hnot
    have hprod := mul_pos (sq_pos_of_pos hd) (sub_pos.mpr hnot)
    rw [hid] at hnear
    nlinarith [sq_nonneg (t-d*u.1)]
  have hu1pos : 0<u.1 := by
    by_contra! hnot
    have hprod := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le hd.le) hnot
    have he : sqDist (vsmul t u) (d,0)=t^2+d^2-2*(t*d)*u.1 := by
      dsimp [sqDist,vsmul]
      nlinarith [congrArg (fun z : ℝ => t^2*z) hunit]
    rw [he] at hnear
    nlinarith [sq_nonneg t,sq_pos_of_pos hd]
  constructor
  · nlinarith
  · apply abs_le.mpr
    constructor <;> nlinarith

/-- A unit point within .46 of a nonnegative multiple of u makes a second
cone of cosine at least .88.  Composition of these two cones gives a first
coordinate greater than 1/3. -/
theorem unit_cap_first {u x : Point} {t : ℝ}
    (hu : sqNorm u=1) (hx : sqNorm x=1) (ht : 0≤t)
    (hux : (77/100 : ℝ)≤u.1) (huy : |u.2|≤63/100)
    (hnear : sqDist x (vsmul t u)≤(23/50 : ℝ)^2) : (1/3 : ℝ)<x.1 := by
  let a := dot x u
  let b := cross x u
  have hid : a^2+b^2=1 := by
    have he : (dot x u)^2+(cross x u)^2=sqNorm x*sqNorm u := by
      dsimp [dot,cross,sqNorm]
      ring
    simpa [a,b,hx,hu] using he
  have hdist : sqDist x (vsmul t u)=(t-a)^2+b^2 := by
    have he : sqDist x (vsmul t u)=sqNorm x+t^2*sqNorm u-2*t*(dot x u) := by
      dsimp [sqDist,vsmul,sqNorm,dot]
      ring
    rw [hx,hu] at he
    change sqDist x (vsmul t u)=(t-a)^2+b^2
    change sqDist x (vsmul t u)=1+t^2*1-2*t*a at he
    nlinarith
  have hexpand : sqDist x (vsmul t u)=1+t^2-2*t*a := by
    rw [hdist]
    nlinarith
  have ha0 : 0<a := by
    by_contra! hnot
    have hprod := mul_nonpos_of_nonneg_of_nonpos ht hnot
    rw [hexpand] at hnear
    nlinarith [sq_nonneg t]
  have hb2 : b^2≤(23/50 : ℝ)^2 := by
    rw [hdist] at hnear
    nlinarith [sq_nonneg (t-a)]
  have ha : (22/25 : ℝ)≤a := by nlinarith
  have hb : |b|≤(23/50 : ℝ) := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hprod : |b*u.2|≤(23/50 : ℝ)*(63/100) := by
    rw [abs_mul]
    exact mul_le_mul hb huy (abs_nonneg _) (by norm_num)
  have hcross : -(23/50 : ℝ)*(63/100)≤b*u.2 := by
    simpa only [neg_mul] using (abs_le.mp hprod).1
  have hmain : (22/25 : ℝ)*(77/100)≤a*u.1 :=
    mul_le_mul ha hux (by norm_num) ha0.le
  have hxrepr : x.1=a*u.1+b*u.2 := by
    dsimp [a,b,dot,cross]
    have he := congrArg (fun z : ℝ => x.1*z) hu
    dsimp [sqNorm] at he
    nlinarith
  linarith

theorem projection_close_first {y x : Point} {d σ : ℝ}
    (hd : 0<d) (hσ : 0≤σ) (hσhi : σ≤23/50)
    (hy : sqDist y (d,0)≤((63/100)*d)^2)
    (hx : sqNorm x=1) (hcover : sqDist x (radialProjection y)≤σ^2) :
    (1/3 : ℝ)<x.1 := by
  have hy0 : 0<length y := by
    by_contra! hnot
    have hz : length y=0 := le_antisymm hnot (length_nonneg y)
    have hyn := length_sq y
    rw [hz] at hyn
    have hyx : y.1=0 := by dsimp [sqNorm] at hyn; nlinarith [sq_nonneg y.2]
    have hyy : y.2=0 := by dsimp [sqNorm] at hyn; nlinarith [sq_nonneg y.1]
    simp [sqDist,hyx,hyy] at hy
    nlinarith [sq_pos_of_pos hd]
  let u := vsmul (1/length y) y
  have hu : sqNorm u=1 := by
    dsimp [u]
    rw [sqNorm_scale,←length_sq y]
    field_simp [hy0.ne']
  have hyrep : y=vsmul (length y) u := by
    ext <;> dsimp [u,vsmul] <;> field_simp [hy0.ne']
  have hproj : radialProjection y=vsmul (min (length y) 1) u := by
    by_cases hlen : 1<length y
    · simp [radialProjection,hlen,min_eq_right hlen.le,u,vsmul]
    · rw [radialProjection,ite_eq_right hlen,min_eq_left (le_of_not_gt hlen)]
      exact hyrep
  have hcone := axis_direction hu hd hy0 (by simpa only [←hyrep] using hy)
  apply unit_cap_first (t := min (length y) 1) hu hx
    (le_min (length_nonneg y) (by norm_num)) hcone.1 hcone.2
  rw [←hproj]
  exact hcover.trans (by nlinarith)

theorem projection_rotation (q : Rotation) (p : Point) :
    radialProjection (q.apply p)=q.apply (radialProjection p) := by
  have hlen : length (q.apply p)=length p := by simp [length,q.sqNorm_apply]
  by_cases hp : 1<length p
  · simp only [radialProjection,hlen,ite_eq_left hp]
    ext <;> dsimp [DiskCovering.Geometry.Basic.Rotation.apply,vsmul] <;> ring
  · simp only [radialProjection,hlen,ite_eq_right hp]

def served (q : Rotation) (c : Point) (σ : ℝ) : Finset Sample :=
  Finset.univ.filter fun j => sqDist (q.inverse.apply (point j)) c≤σ^2

theorem served_card_le_two (q : Rotation) (c : Point) {σ : ℝ}
    (hsmall : 4*σ^2<421/500) : (served q c σ).card≤2 := by
  classical
  by_contra! hlarge
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hlarge
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have hk' := (Finset.mem_filter.mp hk).2
  rcases three_have_far i j k hij hik hjk with h | h | h
  · have hd := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance hi' hj'
    rw [q.inverse.sqDist_apply] at hd
    linarith [far_distance h]
  · have hd := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance hi' hk'
    rw [q.inverse.sqDist_apply] at hd
    linarith [far_distance h]
  · have hd := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance hj' hk'
    rw [q.inverse.sqDist_apply] at hd
    linarith [far_distance h]

/-- The labels marked Near lie in the original outer vertex's distance
cone.  Five other original labels are therefore required by circle coverage. -/
theorem five_non_neighbors {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (raw : ι → Point) (Near : ι → Prop) [DecidablePred Near]
    (q : Rotation) {d σ : ℝ} (hd : 0<d) (hσ : 0≤σ) (hσhi : σ≤23/50)
    (hsmall : 4*σ^2<421/500)
    (hcover : ∀ x : Point, sqNorm x=1 →
      ∃ i∈S, sqDist x (radialProjection (raw i))≤σ^2)
    (hnear : ∀ i∈S, Near i → sqDist (q.apply (raw i)) (d,0)≤((63/100)*d)^2) :
    5≤(S.filter fun i => ¬Near i).card := by
  classical
  let T := S.filter fun i => ¬Near i
  have hcoverSample : ∀ j : Sample,
      ∃ i∈T, j∈served q (radialProjection (raw i)) σ := by
    intro j
    obtain ⟨i,hi,hij⟩ := hcover (q.inverse.apply (point j))
      (by rw [q.inverse.sqNorm_apply,point_unit])
    have hnot : ¬Near i := by
      intro hn
      have hdist := q.sqDist_apply (q.inverse.apply (point j))
        (radialProjection (raw i))
      rw [q.apply_inverse,←projection_rotation] at hdist
      have hfirst := projection_close_first hd hσ hσhi (hnear i hi hn)
        (point_unit j) (hdist.le.trans hij)
      linarith [point_first_le j]
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hnot⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩
  have hfull : T.biUnion (fun i => served q (radialProjection (raw i)) σ)=
      (Finset.univ : Finset Sample) := by
    ext j
    simp only [Finset.mem_biUnion,Finset.mem_univ,iff_true]
    exact hcoverSample j
  have hcard : (T.biUnion (fun i => served q (radialProjection (raw i)) σ)).card ≤
      ∑ i ∈ T, (served q (radialProjection (raw i)) σ).card := Finset.card_biUnion_le
  rw [hfull] at hcard
  have hsum : (∑ i∈T, (served q (radialProjection (raw i)) σ).card)≤2*T.card := by
    calc
      _ ≤ ∑ _i∈T,2 := Finset.sum_le_sum (fun i _ => served_card_le_two q _ hsmall)
      _ = _ := by simp [Nat.mul_comm]
  have hn : 9≤2*T.card := by simpa using hcard.trans hsum
  change 5 ≤ T.card
  omega

end
end DiskCovering.N25.Lower.Geometry.OuterNeighborCount
