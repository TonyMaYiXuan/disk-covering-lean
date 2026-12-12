module

public import DiskCovering.N20.Lower.Residual.Network
public import DiskCovering.N20.Lower.Residual.WeightedForce
public import DiskCovering.N20.Lower.Residual.Tree

@[expose] public section

/-!
Cross-core physical rerouting.  Every hop passes through a named actual target
face witness and therefore costs two actual radius bounds.  A missing source
face uses one of its mapped centers as a virtual witness; the other two rods
follow certified target walks.  The source forces and their zero divergence
are unchanged.  The center map is fixed for the whole source tree; a separate
face pivot is allowed at each leaf and is charged in that leaf's strict budget.
-/

namespace DiskCovering.N20.Lower.Residual.Forest
open Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq sqNorm vsub)

open scoped BigOperators
open Classification.LiteralTransport Geometry.UnitDiskVoronoi

theorem point_distance_comm (a b : Point) :
    length (vsub a b) = length (vsub b a) := by
  unfold length
  congr 1
  dsimp [sqNorm, vsub]
  ring

theorem point_distance_triangle (a b c : Point) :
    length (vsub a c) ≤ length (vsub a b) + length (vsub b c) := by
  have hd := dot_le_length_mul (vsub a b) (vsub b c)
  have ha := length_sq (vsub a b)
  have hb := length_sq (vsub b c)
  have hc := length_sq (vsub a c)
  have hna := length_nonneg (vsub a b)
  have hnb := length_nonneg (vsub b c)
  have hnc := length_nonneg (vsub a c)
  have hid : sqNorm (vsub a c) = sqNorm (vsub a b) + sqNorm (vsub b c) +
      2 * dot (vsub a b) (vsub b c) := by
    dsimp [sqNorm, vsub, dot]
    ring
  nlinarith

structure Hop (F : ℕ) where
  face : Fin F
  first : Fin 3
  last : Fin 3
  deriving DecidableEq, Repr

def walkCheck {B F : ℕ} (T : Network 20 B F) :
    Fin 20 → Fin 20 → List (Hop F) → Bool
  | start, finish, [] => decide (start = finish)
  | start, finish, step :: rest =>
    decide (T.face step.face step.first = start) &&
      walkCheck T (T.face step.face step.last) finish rest

theorem face_hop_bound {B F : ℕ} {T : Network 20 B F} {r : ℝ}
    (x : Realization T r) (hr : 0 ≤ r) (step : Hop F) :
    length (vsub (x.center (T.face step.face step.first))
      (x.center (T.face step.face step.last))) ≤ 2*r := by
  have hl : length (vsub (x.witness step.face)
      (x.center (T.face step.face step.first))) ≤ r :=
    length_le_of_sq_le hr (x.face_rod step.face step.first)
  have hh : length (vsub (x.witness step.face)
      (x.center (T.face step.face step.last))) ≤ r :=
    length_le_of_sq_le hr (x.face_rod step.face step.last)
  have ht := point_distance_triangle (x.center (T.face step.face step.first))
    (x.witness step.face) (x.center (T.face step.face step.last))
  rw [point_distance_comm (x.center (T.face step.face step.first))
    (x.witness step.face)] at ht
  linarith

theorem walkCheck_sound {B F : ℕ} {T : Network 20 B F} {r : ℝ}
    (x : Realization T r) (hr : 0 ≤ r) (start finish : Fin 20)
    (path : List (Hop F)) (hc : walkCheck T start finish path = true) :
    length (vsub (x.center start) (x.center finish)) ≤ r * (2*path.length : ℕ) := by
  induction path generalizing start with
  | nil =>
    unfold walkCheck at hc
    have hs : start = finish := of_decide_eq_true hc
    simp [hs, vsub, length, sqNorm]
  | cons step rest ih =>
    have hs : T.face step.face step.first = start ∧
        walkCheck T (T.face step.face step.last) finish rest = true := by
      simpa only [walkCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
    have hh := face_hop_bound x hr step
    rw [hs.1] at hh
    have ht := ih (T.face step.face step.last) hs.2
    have hd := point_distance_triangle (x.center start)
      (x.center (T.face step.face step.last)) (x.center finish)
    simp only [List.length_cons, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_one] at ht ⊢
    nlinarith

inductive FaceRoute (F : ℕ) where
  | common (face : Fin F) (slot : Fin 3 → Fin 3)
  | pivot (slot : Fin 3) (path : Fin 3 → List (Hop F))

def faceRouteCheck {B F : ℕ} (S T : Network 20 B F)
    (centerMap : Fin 20 → Fin 20) (f : Fin F) : FaceRoute F → Bool
  | .common g slot => decide (∀ j, centerMap (S.face f j) = T.face g (slot j))
  | .pivot p path => decide (∀ j,
      walkCheck T (centerMap (S.face f p)) (centerMap (S.face f j)) (path j) = true)

def faceWeight {F : ℕ} : FaceRoute F → Fin 3 → ℕ
  | .common _ _, _ => 1
  | .pivot _ path, j => 2 * (path j).length

def routeWitness {B F : ℕ} (S : Network 20 B F) (centerMap : Fin 20 → Fin 20)
    {T : Network 20 B F} {r : ℝ} (x : Realization T r) (f : Fin F) :
    FaceRoute F → Point
  | .common g _ => x.witness g
  | .pivot p _ => x.center (centerMap (S.face f p))

theorem faceRouteCheck_sound {B F : ℕ} (S T : Network 20 B F)
    (centerMap : Fin 20 → Fin 20) {r : ℝ} (x : Realization T r)
    (hr : 0 ≤ r) (f : Fin F) (route : FaceRoute F)
    (hc : faceRouteCheck S T centerMap f route = true) (j : Fin 3) :
    length (vsub (routeWitness S centerMap x f route)
      (x.center (centerMap (S.face f j)))) ≤ r * (faceWeight route j : ℝ) := by
  cases route with
  | common g slot =>
    unfold faceRouteCheck at hc
    have h : ∀ j, centerMap (S.face f j) = T.face g (slot j) :=
      of_decide_eq_true hc
    rw [h j]
    simpa [routeWitness, faceWeight] using
      (length_le_of_sq_le (p := vsub (x.witness g) (x.center (T.face g (slot j))))
        hr (x.face_rod g (slot j)))
  | pivot p path =>
    unfold faceRouteCheck at hc
    have h : ∀ j, walkCheck T (centerMap (S.face f p))
        (centerMap (S.face f j)) (path j) = true := of_decide_eq_true hc
    exact walkCheck_sound x hr _ _ (path j) (h j)

def routePlanCheck {B F : ℕ} (S T : Network 20 B F)
    (centerMap : Fin 20 → Fin 20) (route : Fin F → FaceRoute F) : Bool :=
  decide (Function.Bijective centerMap ∧
    (∀ i, centerMap (S.owner i) = T.owner i) ∧
    (∀ f, faceRouteCheck S T centerMap f (route f) = true))

def routedPoint {B F : ℕ} (S : Network 20 B F) (centerMap : Fin 20 → Fin 20)
    (route : Fin F → FaceRoute F) {T : Network 20 B F} {r : ℝ}
    (x : Realization T r) (v : ℕ) : Point :=
  if hA : v < B then x.anchor ⟨v,hA⟩
  else if hC : v < B+20 then x.center (centerMap ⟨v-B,by omega⟩)
  else if hF : v < B+20+F then
    routeWitness S centerMap x ⟨v-B-20,by omega⟩ (route ⟨v-B-20,by omega⟩)
  else (0,0)

theorem routedPoint_anchor {B F : ℕ} (S : Network 20 B F)
    (centerMap : Fin 20 → Fin 20) (route : Fin F → FaceRoute F)
    {T : Network 20 B F} {r : ℝ} (x : Realization T r) (i : Fin B) :
    routedPoint S centerMap route x i.val = x.anchor i := by
  simp [routedPoint, i.isLt]

theorem routedPoint_center {B F : ℕ} (S : Network 20 B F)
    (centerMap : Fin 20 → Fin 20) (route : Fin F → FaceRoute F)
    {T : Network 20 B F} {r : ℝ} (x : Realization T r) (i : Fin 20) :
    routedPoint S centerMap route x (B+i.val) = x.center (centerMap i) := by
  have hn : ¬ B+i.val < B := by omega
  have hc : B+i.val < B+20 := by omega
  have hi : B+i.val-B = i.val := by omega
  simp [routedPoint, hn, hc, hi]

theorem routedPoint_witness {B F : ℕ} (S : Network 20 B F)
    (centerMap : Fin 20 → Fin 20) (route : Fin F → FaceRoute F)
    {T : Network 20 B F} {r : ℝ} (x : Realization T r) (f : Fin F) :
    routedPoint S centerMap route x (B+20+f.val) =
      routeWitness S centerMap x f (route f) := by
  have hn : ¬ B+20+f.val < B := by omega
  have hc : ¬ B+20+f.val < B+20 := by omega
  have hf : B+20+f.val < B+20+F := by omega
  have hi : B+20+f.val-B-20 = f.val := by omega
  simp [routedPoint, hn, hc, hf, hi]

def routedWeight {B F : ℕ} (S : Network 20 B F)
    (route : Fin F → FaceRoute F) (e : RodForce) : ℕ :=
  if e.source < B then 1
  else if hF : B+20 ≤ e.source ∧ e.source < B+20+F then
    let f : Fin F := ⟨e.source-(B+20),by omega⟩
    ∑ j : Fin 3, if e.target = B+(S.face f j).val then faceWeight (route f) j else 0
  else 0

theorem routedWeight_anchor {B F : ℕ} (S : Network 20 B F)
    (route : Fin F → FaceRoute F) (e : RodForce) (i : Fin B)
    (hs : e.source = i.val) : routedWeight S route e = 1 := by
  simp [routedWeight, hs, i.isLt]

theorem routedWeight_face {B F : ℕ} (S : Network 20 B F)
    (route : Fin F → FaceRoute F) (e : RodForce) (f : Fin F) (j : Fin 3)
    (hs : e.source = B+20+f.val) (ht : e.target = B+(S.face f j).val) :
    faceWeight (route f) j ≤ routedWeight S route e := by
  have hA : ¬ e.source < B := by omega
  have hF : B+20 ≤ e.source ∧ e.source < B+20+F := by
    have hf := f.isLt
    omega
  have hidx : (⟨e.source-(B+20),by omega⟩ : Fin F) = f := by
    apply Fin.ext
    simp [hs]
  rw [routedWeight, ite_eq_right hA, dite_eq_left hF]
  dsimp only
  rw [hidx]
  have h := Finset.single_le_sum
    (f := fun k : Fin 3 =>
      if e.target = B+(S.face f k).val then faceWeight (route f) k else 0)
    (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  simpa [ht] using h

theorem routed_rods_sound {B F : ℕ} (S T : Network 20 B F)
    (centerMap : Fin 20 → Fin 20) (route : Fin F → FaceRoute F)
    (hp : routePlanCheck S T centerMap route = true)
    (c : ForceCertificate) (hc : rodsCheck S c = true)
    {r : ℝ} (x : Realization T r) (hr : 0 ≤ r) :
    ∀ e ∈ c.rods,
      length (vsub (routedPoint S centerMap route x e.source)
        (routedPoint S centerMap route x e.target)) ≤
        r * (routedWeight S route e : ℝ) := by
  unfold routePlanCheck at hp
  have hp' : Function.Bijective centerMap ∧
      (∀ i, centerMap (S.owner i) = T.owner i) ∧
      (∀ f, faceRouteCheck S T centerMap f (route f) = true) := of_decide_eq_true hp
  have he : ∀ e ∈ c.rods, RodBinding S e := by
    simpa only [rodsCheck, List.all_eq_true, decide_eq_true_eq] using hc
  intro e hem
  rcases he e hem with ⟨i,hs,ht⟩ | ⟨i,hs,ht⟩ | ⟨f,j,hs,ht⟩
  · rw [routedWeight_anchor S route e i hs, hs, ht,
      routedPoint_anchor, routedPoint_center, hp'.2.1 i]
    simpa using length_le_of_sq_le (p := vsub (x.anchor i) (x.center (T.owner i)))
      hr (x.left_rod i)
  · rw [routedWeight_anchor S route e i hs, hs, ht,
      routedPoint_anchor, routedPoint_center, hp'.2.1 (finRotate B i)]
    simpa using length_le_of_sq_le
      (p := vsub (x.anchor i) (x.center (T.owner (finRotate B i)))) hr (x.right_rod i)
  · have hw := routedWeight_face S route e f j hs ht
    have hwR : (faceWeight (route f) j : ℝ) ≤ (routedWeight S route e : ℝ) := by
      exact_mod_cast hw
    have hb := faceRouteCheck_sound S T centerMap x hr f (route f) (hp'.2.2 f) j
    rw [hs, ht, routedPoint_witness, routedPoint_center]
    exact hb.trans (mul_le_mul_of_nonneg_left hwR hr)

def routedLeafCheck {n F : ℕ} (S T : Network 20 (n+1) F)
    (centerMap : Fin 20 → Fin 20) (route : Fin F → FaceRoute F)
    (c : ForceCertificate) (b : AngleBox n) : Bool :=
  c.check && decide (c.boundary = n+1) && rodsCheck S c && capsCheck c b &&
    routePlanCheck S T centerMap route && weightedMarginCheck c (routedWeight S route)

theorem routedLeaf_sound {n F : ℕ} (S T : Network 20 (n+1) F)
    (centerMap : Fin 20 → Fin 20) (route : Fin F → FaceRoute F)
    (c : ForceCertificate) (b : AngleBox n)
    (hc : routedLeafCheck S T centerMap route c b = true)
    {r : ℝ} (x : Realization T r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ (27084817843999 : ℝ)/10^14)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i))
    (hu : InBox b u) : False := by
  have hs : c.check = true ∧ c.boundary = n+1 ∧ rodsCheck S c = true ∧
      capsCheck c b = true ∧ routePlanCheck S T centerMap route = true ∧
      weightedMarginCheck c (routedWeight S route) = true := by
    simpa only [routedLeafCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
  obtain ⟨hlen,hcaps⟩ := capsCheck_sound hs.2.2.2.1
  let z := routedPoint S centerMap route x
  have hz0 : z 0 = (1,0) := by
    simpa [z] using (routedPoint_anchor S centerMap route x
      (0 : Fin (n+1))).trans hbase
  have hpoint (i : Fin c.caps.length) :
      z (i.val+1) = boundaryPoint (u (Fin.cast hlen i)) := by
    have hidx : (Fin.cast hlen i).succ.val = i.val+1 := rfl
    dsimp only [z]
    rw [← hidx, routedPoint_anchor, hangle]
  have hunit (i : Fin c.caps.length) : length (z (i.val+1)) = 1 := by
    rw [hpoint, length, boundaryPoint_sqNorm]
    norm_num
  have hcap (i : Fin c.caps.length) :
      ((c.caps.get i).offset : ℝ) ≤
        1000 * dot (c.caps.get i).normal.real (z (i.val+1)) := by
    rw [hpoint]
    exact arcCheck_sound _ _ _ (hcaps i) (hu (Fin.cast hlen i))
  have hrods := routed_rods_sound S T centerMap route hs.2.2.2.2.1 c hs.2.2.1 x hr
  apply c.excludes_weighted (c.valid_of_check hs.1) (routedWeight S route)
    hs.2.2.2.2.2 z hz0 hunit hcap
  intro e hem
  exact (hrods e hem).trans
    (mul_le_mul_of_nonneg_right hrU (Nat.cast_nonneg _))

end DiskCovering.N20.Lower.Residual.Forest
