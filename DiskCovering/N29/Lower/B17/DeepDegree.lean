module

public import DiskCovering.N29.Lower.B17.K11.Moments
public import DiskCovering.N29.Lower.B17.K10.Geometry
public import DiskCovering.N29.Lower.B17.K11.Rim
meta import DiskCovering.N29.Lower.B17.K11.Moments
meta import DiskCovering.N29.Lower.B17.K10.Geometry
meta import DiskCovering.N29.Lower.B17.K11.Rim

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenDeepDegree
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Circle.HarmonicCircleMass Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators

def linear : ℚ := -6/5
def curved : ℚ := 1/2
def cap : ℚ := 39/50
def bracket (T S Y : Bounds) : Bounds :=
  let z := scaleBounds (mulBounds (subBounds (subBounds (tSquared T) (tSquared S)) Y) (invRange S)) (1/2)
  addBounds (scaleBounds z linear) (scaleBounds (mulBounds S (subBounds (tSquared z) (scaleBounds Y (1/2)))) curved)
def ceiling (T S Y : Bounds) := proposeAngle (S.lo/2)+(mulBounds (radical S) (bracket T S Y)).hi
def reject (T S : Bounds) := decide (eccentricity<T.lo-S.hi ∨ eccentricity<S.lo-T.hi)
def leaf (T S : Bounds) := decide (0<S.lo ∧ S.hi≤2 ∧ CheckSqrt (radicalIn S) (radical S) ∧
    ceiling T S (yLow T S)≤cap ∧ ceiling T S (pointBounds (eccentricity^2))≤cap) &&
    Exact.Interval.InverseTrigUpper.acosCheck (S.lo/2) (proposeAngle (S.lo/2))
def moreT (T S : Bounds) := decide (S.hi-S.lo≤T.hi-T.lo)
def run (T S : Bounds) : ℕ→Bool
  | 0 => reject T S || leaf T S
  | k+1 => (reject T S || leaf T S) || (if moreT T S then
      run (Geometry.Circle.HarmonicCapTree.leftHalf T) S k && run (Geometry.Circle.HarmonicCapTree.rightHalf T) S k
    else run T (Geometry.Circle.HarmonicCapTree.leftHalf S) k && run T (Geometry.Circle.HarmonicCapTree.rightHalf S) k)

def startT : Bounds := ⟨B18.Classification.Eighteen.Chord.q-3,2+eccentricity⟩
def startS : Bounds := ⟨B18.Classification.Eighteen.Chord.q-3-eccentricity,2⟩
theorem checked : run startT startS 9=true := by native_decide

noncomputable section
theorem bracket_cover {T S Y : Bounds} {t s y : ℝ} (pos : 0<S.lo)
    (ht : Contains T t) (hs : Contains S s) (hy : Contains Y y) :
    let z := (t^2-s^2-y)/(2*s)
    Contains (bracket T S Y) ((linear:ℝ)*z+(curved:ℝ)*s*(z^2-y/2)) := by
  have inv := Exact.Interval.inv (c:=invRange S) ⟨Or.inl pos,le_rfl,le_rfl⟩ hs
  have zz := scaleBounds_contains (mulBounds_contains (subBounds_contains (subBounds_contains
    (mulBounds_contains ht ht) (mulBounds_contains hs hs)) hy) inv) (1/2)
  have zz' : Contains (scaleBounds (mulBounds (subBounds (subBounds (tSquared T) (tSquared S)) Y) (invRange S)) (1/2)) ((t^2-s^2-y)/(2*s)) := by
    have eq : (t^2-s^2-y)/(2*s) = (t*t-s*s-y)*s⁻¹*((1/2:ℚ):ℝ) := by
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
      ring
    rw [eq]
    exact zz
  have row := addBounds_contains (scaleBounds_contains zz' linear) (scaleBounds_contains (mulBounds_contains hs
    (subBounds_contains (mulBounds_contains zz' zz') (scaleBounds_contains hy (1/2)))) curved)
  dsimp only
  convert row using 1
  · rfl
  · push_cast
    ring

theorem sound {T S : Bounds} {t s y : ℝ} (k : ℕ) (ok : run T S k=true)
    (ht : Contains T t) (hs : Contains S s) (gap : |t-s|≤(eccentricity:ℝ))
    (low : (t-s)^2≤y) (high : y≤(eccentricity:ℝ)^2) : capMass linear curved t s y≤(cap:ℝ) := by
  have stop {A B : Bounds} (done : (reject A B || leaf A B)=true) (ht : Contains A t) (hs : Contains B s) :
      capMass linear curved t s y≤(cap:ℝ) := by
    rcases Bool.or_eq_true_iff.mp done with skip|yes
    · rcases of_decide_eq_true skip with l|r
      · have h : (eccentricity:ℝ)<(A.lo:ℝ)-B.hi := by exact_mod_cast l
        linarith only [(abs_le.mp gap).2,ht.1,hs.2,h]
      · have h : (eccentricity:ℝ)<(B.lo:ℝ)-A.hi := by exact_mod_cast r
        linarith only [(abs_le.mp gap).1,ht.2,hs.1,h]
    obtain ⟨raw,test⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨bp,_,root,lo,hi⟩ := of_decide_eq_true raw
    have sl : 0<(B.lo:ℝ) := by exact_mod_cast bp
    have sp := sl.trans_le hs.1
    have sq := Exact.Interval.sqrt root (x:=1-s^2/4) (by
      constructor <;> dsimp [radicalIn] <;> push_cast <;> nlinarith only [pow_le_pow_left₀ sl.le hs.1 2,pow_le_pow_left₀ sp.le hs.2 2])
    have ac := Exact.Interval.InverseTrigUpper.acos_sound test (x:=s/2) (by push_cast;linarith only [hs.1])
    have endpoint {Y : Bounds} {v : ℝ} (limit : ceiling A B Y≤cap) (hv : Contains Y v) :
        capMass linear curved t s v≤(cap:ℝ) := by
      have prod := (mulBounds_contains sq (bracket_cover bp ht hs hv)).2
      have total : (proposeAngle (B.lo/2):ℝ)+(mulBounds (radical B) (bracket A B Y)).hi≤(cap:ℝ) := by
        unfold ceiling at limit;exact_mod_cast limit
      exact (add_le_add ac prod).trans total
    exact Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (by norm_num [curved]) sp ⟨low,high⟩
      (endpoint lo (by
        simpa only [yLow,tSquared,pow_two] using
          (mulBounds_contains (subBounds_contains ht hs) (subBounds_contains ht hs))))
      (endpoint hi (by
        rw [←Rat.cast_pow]
        exact pointBounds_contains (eccentricity^2)))
  induction k generalizing T S with
  | zero => exact stop ok ht hs
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with z|descend
    · exact stop z ht hs
    by_cases axis : moreT T S
    · rw [ite_eq_left axis] at descend
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp descend
      rcases Geometry.Circle.HarmonicCapTree.midpoint_cases ht with h|h
      · exact ih l h hs
      · exact ih r h hs
    · rw [ite_eq_right axis] at descend
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp descend
      rcases Geometry.Circle.HarmonicCapTree.midpoint_cases hs with h|h
      · exact ih l ht h
      · exact ih r ht h

/-- P is an actual neighbor center and X is the moving deep center in the cap integral. -/
theorem neighbor_cap {P X : Point} (rad : (B18.Classification.Eighteen.Chord.q:ℝ)-3≤length P) (ecc : length X≤(eccentricity:ℝ))
    (near : length (vsub P X)≤2) :
    capMass linear curved (length P) (length (vsub P X)) (sqNorm X)≤(cap:ℝ) := by
  let t := length P
  let s := length (vsub P X)
  have a := length_vsub_triangle P X (0,0)
  have b := length_vsub_triangle P (0,0) X
  rw [length_vsub_zero,length_vsub_zero] at a
  rw [length_vsub_zero,length_zero_vsub] at b
  have w : |t-s|≤length X := abs_le.mpr ⟨by dsimp [s,t];linarith,by dsimp [s,t];linarith⟩
  have sq := pow_le_pow_left₀ (abs_nonneg _) w 2
  rw [sq_abs,length_sq] at sq
  have high := pow_le_pow_left₀ (length_nonneg _) ecc 2
  rw [length_sq] at high
  have eccNorm := ecc
  norm_num [eccentricity] at eccNorm
  apply sound 9 checked (s:=s) (t:=t) _ _ (w.trans ecc) sq high
  · constructor <;> dsimp [startT,t] <;> push_cast <;> linarith only [rad,a,eccNorm,near]
  · constructor <;> dsimp [startS,s] <;> push_cast <;> linarith only [rad,a,eccNorm,near]

theorem of_budget {ι : Type*} [DecidableEq ι] {N : Finset ι} (p : ι→Point) (x : Point)
    (h : Real.pi≤∑ i∈N,capMass linear curved (length (p i)) (length (vsub (p i) x)) (sqNorm x))
    (ecc : length x≤(eccentricity:ℝ)) (rad : ∀ i∈N,(B18.Classification.Eighteen.Chord.q:ℝ)-3≤length (p i))
    (near : ∀ i∈N,length (vsub (p i) x)≤2) : 5≤N.card := by
  have total := h.trans (Finset.sum_le_sum (fun i hi => neighbor_cap (rad i hi) ecc (near i hi)))
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  by_contra! fewer
  have k : (N.card:ℝ)≤4 := by exact_mod_cast (show N.card≤4 by omega)
  norm_num [cap] at total
  linarith only [total,k,Real.pi_gt_d2]

theorem density : 0≤densityMinimum (linear:ℝ) (curved:ℝ) (49/100) := by
  norm_num [densityMinimum,minimumPoint,linear,curved]

theorem eleven {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} (T : Original D Q) : 5≤T.marked.card := by
  have rad (i) (near : i∈neighbors D.labels.1 T.x) : (B18.Classification.Eighteen.Chord.q:ℝ)-3≤length (scaled d i) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (T.image.symm ▸ near)
    exact T.mass.2.2.1 _ (T.labels.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have k := of_budget (scaled d) (scaled d T.x)
    (T.mass.2.2.2.2.2.2.2 linear curved (by norm_num [curved]) density) T.mass.1 rad T.mass.2.2.2.2.1
  rwa [←T.image,Finset.card_image_of_injective _ T.labels.1] at k

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem original_star (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {x : Fin n}
    (no : x∉positiveOwners d) (ecc : length (scaled d x)≤(eccentricity:ℝ))
    (rad : ∀ i∈neighbors D.labels.1 x,(B18.Classification.Eighteen.Chord.q:ℝ)-3≤length (scaled d i)) :
    5≤(neighbors D.labels.1 x).card := by
  let N := neighbors D.labels.1 x
  let Z := scaled d
  have total := moving_budget_of_density (b:=linear) (c:=curved) (fun j : N => Z j.val) (Z x) (by norm_num [curved]) density
    (ecc.trans (by norm_num [eccentricity,B18.Classification.Eighteen.Chord.q])) (fun j => by
      have t := length_vsub_triangle (Z j.val) (Z x) (0,0)
      rw [length_vsub_zero,length_vsub_zero] at t
      have h := rad j.val j.property
      change (B18.Classification.Eighteen.Chord.q:ℝ)-3≤length (Z j.val) at h
      change length (Z x)≤(eccentricity:ℝ) at ecc
      norm_num [eccentricity,B18.Classification.Eighteen.Chord.q] at ecc h
      linarith only [ecc,h,t]) (by
        intro u unit
        obtain ⟨i,hi,h⟩ := K10.Classification.SeventeenTen.neighbors_cover D L.covering hu no unit
        refine ⟨⟨i,hi⟩,?_⟩
        simpa only [sqDist,sqNorm,vsub,Z,one_pow,length_sq] using pow_le_pow_left₀ (length_nonneg _) h 2)
  exact of_budget Z (Z x) (N:=N) (by
    rw [←Finset.sum_coe_sort N]
    exact total) ecc rad
    (fun i hi => by rw [length_vsub_swap]; exact K11.Classification.SeventeenEleven.edge_legs D L.covering hu hi)

theorem single (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) {x : Fin n}
    (one : OneDeep d r x) : 5≤(neighbors D.labels.1 x).card := by
  have hr := cover_radius_pos L.covering
  have qr := (lt_div_iff₀ hr).mp (scaled_target hr hu)
  have qp : 0<(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [B18.Classification.Eighteen.Chord.q]
  have xd : x∈deeps d r := one.sole.symm ▸ Finset.mem_singleton_self _
  apply original_star L hu (fun h => DiskCovering.N29.Lower.Classification.NineDisk.mem_others.mp (Finset.mem_sdiff.mp xd).1 (W.positive_touch h))
  · rw [K10.Classification.SeventeenTen.radial]
    have h := mul_le_mul_of_nonneg_left one.eccentricity qp.le
    norm_num [eccentricity,B18.Classification.Eighteen.Chord.q] at h qr ⊢
    linarith only [h,qr]
  · intro i near
    have high : 1-3*r≤length (d i) := by
      by_cases t : i∈DiskCovering.N29.Lower.Classification.NineDisk.touches d r
      · linarith only [DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i t,hr]
      by_contra out
      have other := DiskCovering.N29.Lower.Classification.NineDisk.mem_others.mpr t
      have low : i∈deeps d r := Finset.mem_sdiff.mpr ⟨other,fun h => out (Finset.mem_filter.mp h).2⟩
      exact not_self D.labels.1 x (Finset.mem_singleton.mp (one.sole ▸ low) ▸ near)
    rw [K10.Classification.SeventeenTen.radial]
    nlinarith only [qr,mul_le_mul_of_nonneg_left high qp.le]

theorem pair (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    {x y : Fin n} (full : Q=Finset.univ \ positiveOwners d)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) (obs : K10.Classification.SeventeenTen.Pair d D.labels.1 x y) :
    y∈neighbors D.labels.1 x ∨ (5≤(neighbors D.labels.1 x).card ∧
      (length (scaled d y)≤(eccentricity:ℝ) → 5≤(neighbors D.labels.1 y).card)) := by
  by_cases adj : y∈neighbors D.labels.1 x
  · exact Or.inl adj
  have same (i j : Fin n) (id : Q \ shell Q (positiveOwners d) D.labels.1={i,j})
      (un : j∉neighbors D.labels.1 i) (ecc : length (scaled d i)≤(eccentricity:ℝ)) :
      5≤(neighbors D.labels.1 i).card := by
    have im : i∈Q \ shell Q (positiveOwners d) D.labels.1 := id.symm ▸ (by simp)
    have no : i∉positiveOwners d := (Finset.mem_sdiff.mp (full ▸ (Finset.mem_sdiff.mp im).1)).2
    apply original_star L hu no ecc
    intro k near
    rw [show (B18.Classification.Eighteen.Chord.q:ℝ)-3=(K10.Classification.SeventeenTen.shellR:ℝ) by norm_num [B18.Classification.Eighteen.Chord.q,K10.Classification.SeventeenTen.shellR]]
    apply K10.Classification.SeventeenTen.far (Q:=Q) D L W hu (Sdef:=rfl) k
    by_cases own : k∈positiveOwners d
    · exact Finset.mem_union_right _ own
    apply Finset.mem_union_left
    by_contra out
    have km : k∈Q := full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,own⟩
    have tags : k∈({i,j}:Finset (Fin n)) := id ▸ Finset.mem_sdiff.mpr ⟨km,out⟩
    rcases Finset.mem_insert.mp tags with rfl|kj
    · exact not_self _ _ near
    · exact un (Finset.mem_singleton.mp kj ▸ near)
  have xc : length (scaled d x)≤(eccentricity:ℝ) := not_lt.mp (fun e => adj (obs.2.2.2 e).1)
  exact Or.inr ⟨same x y deep adj xc, same y x (by simpa only [Finset.pair_comm y x] using deep)
    (fun e => adj (neighbor_symm e))⟩

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenDeepDegree
