module

public import DiskCovering.N18.Lower.Residual.DataTransport
public import DiskCovering.N18.Lower.Residual.AngleTransport
public import DiskCovering.N18.Lower.Classification.Census
public import DiskCovering.N18.Lower.Candidate.DataTree
public import DiskCovering.N18.Lower.NativeKernel
meta import DiskCovering.N18.Lower.Residual.DataTransport
meta import DiskCovering.N18.Lower.Residual.AngleTransport
meta import DiskCovering.N18.Lower.Classification.Census
meta import DiskCovering.N18.Lower.Candidate.DataTree

@[expose] public section

/-!
The full angle domain survives canonical graph transport.  For every one
of the 11138 actual census routes, compare the entire closed source DBM,
after the correct reflected-anchor map and integer turn changes, with the
actual target forest DBM.  This is a finite rational check, separate from
the theorem transporting arbitrary real angle vectors.  It does not compare
only coordinate boxes or individual force leaves.
-/

namespace DiskCovering.N18.Lower.Residual.Forest.CensusDomain
open Geometry.Basic (length)
open Classification.Census DiskCovering.N18.Lower.Exact.RationalBoxTree

structure Target where
  anchors : Nat
  graph : Graph anchors
  matrix : QDBM (anchors+1)

def Target.ofCertified (c : CertifiedCase) : Target :=
  ⟨c.anchors, c.graph, c.matrix⟩

/-- Read the graph and domain of the actual certificate at the census index. -/
def entry (i : Nat) : Target :=
  if hi : i < 5058 then
    Target.ofCertified (DiskCovering.N18.Lower.Residual.Forest.Data.noncandidateCase ⟨i, hi⟩)
  else ⟨11, Candidate.Data.actualTree.graph, Candidate.Data.actualTree.matrix⟩

def closedModelMatrix (m : NormalForm) : IntDBM m.kernel.branch.B :=
  if hB : 0 < m.kernel.branch.B then
    (DiskCovering.Exact.Root.IntegerDifferenceBounds.close (modelEdges m hB) (cacheMatrix (baseMatrix m.kernel.branch.B))).getD
      (baseMatrix m.kernel.branch.B)
  else baseMatrix m.kernel.branch.B

theorem closedModelMatrix_contains {m : NormalForm} (A : AngleRealization m) :
    (closedModelMatrix m).Contains A.x := by
  have hb : (cacheMatrix (baseMatrix m.kernel.branch.B)).Contains A.x := by
    simpa only [cacheMatrix_eq] using A.base
  obtain ⟨M,hM,hcontains⟩ := DiskCovering.Exact.Root.IntegerDifferenceBounds.close_preserves (modelEdges m A.boundary_pos) _ hb A.windows
  simpa only [closedModelMatrix,dite_eq_left A.boundary_pos,hM,Option.getD_some] using hcontains

def entryMatrix (target i j : Nat) : ℚ :=
  let T := entry target
  T.matrix ⟨i%(T.anchors+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
    ⟨j%(T.anchors+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

def routeDomainCheck (i : Nat) : Bool :=
  let m := modelAt i
  let t := transportAt i
  if hB : 0 < m.kernel.branch.B then
    decide ((entry (routeAt i).target).anchors+1 = m.kernel.branch.B) &&
    transportedMatrixCheck hB (t.center 0) t.reflected (closedModelMatrix m)
      (fun u v => entryMatrix (routeAt i).target u.val v.val)
  else false

def allRouteDomainsCheck : Bool := (List.range angularDomain.length).all routeDomainCheck

private def targetSummary (k : Nat) : Nat × Array (Array ℚ) :=
  let T := entry k
  let B := T.anchors + 1
  (T.anchors, Array.ofFn (n := B) fun u => Array.ofFn (n := B) fun v => T.matrix u v)

private def cachedTarget (cache : Array (Nat × Array (Array ℚ))) (k : Nat) : Nat × Array (Array ℚ) :=
  if h : k < cache.size then cache[k] else targetSummary k

private def routeDomainCheckFast (models : Array NormalForm)
    (cache : Array (Nat × Array (Array ℚ))) (i : Nat) : Bool :=
  let m := models.getD i emptyModel
  let r := routeAt i
  let B := m.kernel.branch.B
  if 0 < B then
    let (anc, mat) := cachedTarget cache r.target
    let edges := DiskCovering.N18.Lower.NativeKernel.modelEdgesNat B (m.fans.map fun f => f.map Classification.Census.Cap.removed)
    let M := DiskCovering.N18.Lower.NativeKernel.closedModelTableNative B edges
    decide (anc + 1 = B) &&
      DiskCovering.N18.Lower.NativeKernel.transportedMatrixCheckNative B (r.centerMap.getD 0 0) r.reflected M mat
  else false

private def allRouteDomainsCheckFastAux (models : Array NormalForm)
    (cache : Array (Nat × Array (Array ℚ))) (n : Nat) :
    Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := n - (r + 1)
      routeDomainCheckFast models cache i && allRouteDomainsCheckFastAux models cache n r

private def allRouteDomainsCheckFast : Bool :=
  let models := (fullDomain.filter angularCheckFast).toArray
  let cache := Array.ofFn (n := 5059) fun k => targetSummary k.val
  let n := models.size
  allRouteDomainsCheckFastAux models cache n n

private theorem closedModelTableNative_view (m : NormalForm) (hB : 0 < m.kernel.branch.B) :
    DiskCovering.Exact.Root.IntegerDifferenceBounds.view
      (DiskCovering.N18.Lower.NativeKernel.closedModelTableNative m.kernel.branch.B
        (DiskCovering.N18.Lower.NativeKernel.modelEdgesNat m.kernel.branch.B (m.fans.map fun f => f.map Classification.Census.Cap.removed))) =
      closedModelMatrix m := by
  unfold DiskCovering.N18.Lower.NativeKernel.closedModelTableNative closedModelMatrix
  simp only [hB, ↓reduceDIte, ↓reduceIte]
  rw [modelEdgesNat_eq m hB, baseMatrixNative_eq, closeTableNative_eq]
  rw [cacheMatrix_eq, DiskCovering.Exact.Root.IntegerDifferenceBounds.close_eq_fast]
  unfold DiskCovering.Exact.Root.IntegerDifferenceBounds.closeFast
  cases DiskCovering.Exact.Root.IntegerDifferenceBounds.closeTable (modelEdges m hB)
      (DiskCovering.Exact.Root.IntegerDifferenceBounds.ofMatrix (baseMatrix m.kernel.branch.B)) with
  | none => exact DiskCovering.Exact.Root.IntegerDifferenceBounds.view_ofMatrix _
  | some M => rfl

private theorem anchorPreimage_val (B : Nat) (hB : 0 < B) (shift : Nat) (reflected : Bool) (j : Fin B) :
    (anchorPreimage B hB shift reflected j).val = DiskCovering.N18.Lower.NativeKernel.anchorPreimageNat B shift reflected j.val := rfl

private theorem phaseWrap_eq (B : Nat) (hB : 0 < B) (shift : Nat) (reflected : Bool) (j : Fin B) :
    phaseWrap B hB shift reflected j = DiskCovering.N18.Lower.NativeKernel.phaseWrapNat B shift reflected j.val := by
  unfold phaseWrap DiskCovering.N18.Lower.NativeKernel.phaseWrapNat
  simp only [anchorPreimage_val]
  rfl

private theorem int_div100k_le_rat (lhs : Int) (q : ℚ) :
    lhs * Int.ofNat q.den ≤ 100000 * q.num ↔ (lhs : ℚ) / 100000 ≤ q := by
  have hdenPos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have h100Pos : (0 : ℚ) < (100000 : ℚ) := by norm_num
  conv_rhs => rw [← Rat.num_div_den q]
  rw [div_le_div_iff₀ h100Pos hdenPos]
  have h1 : ((lhs * Int.ofNat q.den : Int) : ℚ) = (lhs : ℚ) * (q.den : ℚ) := by push_cast; rfl
  have h2 : ((100000 * q.num : Int) : ℚ) = (q.num : ℚ) * 100000 := by push_cast; ring
  rw [← h1, ← h2]
  exact (Int.cast_le (R := ℚ)).symm

private theorem transportedBoundLeRat_eq {B : Nat} (hB : 0 < B) (shift : Nat) (reflected : Bool)
    (M : DiskCovering.Exact.Root.IntegerDifferenceBounds.Table) (u v : Fin B) (q : ℚ) :
    DiskCovering.N18.Lower.NativeKernel.transportedBoundLeRat B shift reflected M u.val v.val q =
      decide (transportedBound B hB shift reflected (DiskCovering.Exact.Root.IntegerDifferenceBounds.view M) u v ≤ q) := by
  unfold DiskCovering.N18.Lower.NativeKernel.transportedBoundLeRat transportedBound DiskCovering.N18.Lower.NativeKernel.dbmGet
    DiskCovering.Exact.Root.IntegerDifferenceBounds.view
  simp only [anchorPreimage_val, phaseWrap_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  let raw : Int :=
    if reflected then
      (M.getD (DiskCovering.N18.Lower.NativeKernel.anchorPreimageNat B shift reflected v.val) #[]).getD
        (DiskCovering.N18.Lower.NativeKernel.anchorPreimageNat B shift reflected u.val) 0
    else
      (M.getD (DiskCovering.N18.Lower.NativeKernel.anchorPreimageNat B shift reflected u.val) #[]).getD
        (DiskCovering.N18.Lower.NativeKernel.anchorPreimageNat B shift reflected v.val) 0
  let lhs : Int :=
    raw + 100000 * ((DiskCovering.N18.Lower.NativeKernel.phaseWrapNat B shift reflected v.val : Int) -
      (DiskCovering.N18.Lower.NativeKernel.phaseWrapNat B shift reflected u.val : Int))
  have hcast :
      ((raw : ℚ) +
        100000 *
          ((DiskCovering.N18.Lower.NativeKernel.phaseWrapNat B shift reflected v.val : ℚ) -
            (DiskCovering.N18.Lower.NativeKernel.phaseWrapNat B shift reflected u.val : ℚ))) = (lhs : ℚ) := by
    dsimp only [lhs]
    push_cast
    rfl
  change lhs * Int.ofNat q.den ≤ 100000 * q.num ↔
    ((raw : ℚ) +
      100000 *
        ((DiskCovering.N18.Lower.NativeKernel.phaseWrapNat B shift reflected v.val : ℚ) -
          (DiskCovering.N18.Lower.NativeKernel.phaseWrapNat B shift reflected u.val : ℚ))) / 100000 ≤ q
  rw [hcast]
  exact int_div100k_le_rat lhs q

private theorem transportedMatrixCheckNative_sound {B : Nat} (hB : 0 < B)
    (shift : Nat) (reflected : Bool) (M : DiskCovering.Exact.Root.IntegerDifferenceBounds.Table)
    (mat : Array (Array ℚ)) (target : Fin B → Fin B → ℚ)
    (hmat : ∀ u v : Fin B, (mat.getD u.val #[]).getD v.val 0 = target u v)
    (hok : DiskCovering.N18.Lower.NativeKernel.transportedMatrixCheckNative B shift reflected M mat = true) :
    transportedMatrixCheck hB shift reflected (DiskCovering.Exact.Root.IntegerDifferenceBounds.view M) target = true := by
  rw [transportedMatrixCheck_spec]
  have hgoJ : ∀ (i : Fin B) (rj : Nat), rj ≤ B →
      DiskCovering.N18.Lower.NativeKernel.transportedMatrixCheckJ B shift reflected M i.val (mat.getD i.val #[]) rj = true →
      ∀ v : Fin B, B - rj ≤ v.val →
        transportedBound B hB shift reflected (DiskCovering.Exact.Root.IntegerDifferenceBounds.view M) i v ≤ target i v := by
    intro i rj hrj h v hv
    induction rj with
    | zero => omega
    | succ rj ih =>
        simp only [DiskCovering.N18.Lower.NativeKernel.transportedMatrixCheckJ, Bool.and_eq_true] at h
        by_cases hveq : v.val = B - (rj + 1)
        · have hlt : B - (rj + 1) < B := by omega
          have hvfin : v = ⟨B - (rj + 1), hlt⟩ := Fin.ext hveq
          rw [hvfin]
          have h1 := h.1
          rw [hmat i ⟨B - (rj + 1), hlt⟩] at h1
          rw [transportedBoundLeRat_eq hB shift reflected M i ⟨B - (rj + 1), hlt⟩] at h1
          exact of_decide_eq_true h1
        · exact ih (by omega) h.2 (by omega)
  have hgoI : ∀ (ri : Nat), ri ≤ B →
      DiskCovering.N18.Lower.NativeKernel.transportedMatrixCheckI B shift reflected M mat ri = true →
      ∀ u v : Fin B, B - ri ≤ u.val →
        transportedBound B hB shift reflected (DiskCovering.Exact.Root.IntegerDifferenceBounds.view M) u v ≤ target u v := by
    intro ri hri h u v hu
    induction ri with
    | zero => omega
    | succ ri ih =>
        simp only [DiskCovering.N18.Lower.NativeKernel.transportedMatrixCheckI, Bool.and_eq_true] at h
        by_cases hueq : u.val = B - (ri + 1)
        · have hlt : B - (ri + 1) < B := by omega
          have hufin : u = ⟨B - (ri + 1), hlt⟩ := Fin.ext hueq
          rw [hufin]
          exact hgoJ ⟨B - (ri + 1), hlt⟩ B (Nat.le_refl _) h.1 v (by omega)
        · exact ih (by omega) h.2 (by omega)
  intro u v
  exact hgoI B (Nat.le_refl _) hok u v (by omega)

private theorem cachedTarget_ofFn (k : Nat) :
    cachedTarget (Array.ofFn (n := 5059) fun j => targetSummary j.val) k = targetSummary k := by
  unfold cachedTarget
  split_ifs with hlt
  · simp [Array.size_ofFn] at hlt ⊢
  · rfl

private theorem routeDomainCheckFast_sound (n : Nat) (models : Array NormalForm)
    (hmodels : ∀ i < n, models.getD i emptyModel = modelAt i)
    (cache : Array (Nat × Array (Array ℚ)))
    (hcache : ∀ k, cachedTarget cache k = targetSummary k)
    (i : Nat) (hi : i < n)
    (h : routeDomainCheckFast models cache i = true) :
    routeDomainCheck i = true := by
  unfold routeDomainCheckFast at h
  dsimp only at h
  rw [hmodels i hi, hcache (routeAt i).target] at h
  unfold routeDomainCheck
  by_cases hB : 0 < (modelAt i).kernel.branch.B
  · simp only [hB, ↓reduceIte, ↓reduceDIte] at h ⊢
    simp only [targetSummary, Bool.and_eq_true] at h
    refine Bool.and_eq_true_iff.mpr ⟨h.1, ?_⟩
    have hanc : (entry (routeAt i).target).anchors + 1 = (modelAt i).kernel.branch.B :=
      of_decide_eq_true h.1
    rw [← closedModelTableNative_view (modelAt i) hB]
    apply transportedMatrixCheckNative_sound hB ((transportAt i).center 0) (transportAt i).reflected _ _ _ _ h.2
    intro u v
    have hu : u.val < (entry (routeAt i).target).anchors + 1 := by omega
    have hv : v.val < (entry (routeAt i).target).anchors + 1 := by omega
    simp [Array.getD, hu, hv, entryMatrix, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  · simp [hB] at h

private theorem allRouteDomainsCheckFastAux_sound (n : Nat) (models : Array NormalForm)
    (hmodels : ∀ i < n, models.getD i emptyModel = modelAt i)
    (cache : Array (Nat × Array (Array ℚ)))
    (hcache : ∀ k, cachedTarget cache k = targetSummary k)
    (r : Nat) (hr : r ≤ n)
    (hok : allRouteDomainsCheckFastAux models cache n r = true) :
    ∀ i, n - r ≤ i → i < n → routeDomainCheck i = true := by
  induction r with
  | zero => intro i _ _; omega
  | succ r ih =>
      intro i hi1 hi2
      simp only [allRouteDomainsCheckFastAux, Bool.and_eq_true] at hok
      by_cases heq : i = n - (r + 1)
      · subst heq
        exact routeDomainCheckFast_sound n models hmodels cache hcache _ hi2 hok.1
      · exact ih (by omega) hok.2 i (by omega) hi2

private theorem allRouteDomainsCheckFast_sound (h : allRouteDomainsCheckFast = true) :
    allRouteDomainsCheck = true := by
  unfold allRouteDomainsCheckFast at h
  dsimp only at h
  have hlist : fullDomain.filter angularCheckFast = angularDomain := by
    unfold angularDomain
    rw [angularCheck_eq_fast]
  have hsz : (fullDomain.filter angularCheckFast).toArray.size = angularDomain.length := by
    simp [hlist]
  have hmodels : ∀ i < angularDomain.length,
      (fullDomain.filter angularCheckFast).toArray.getD i emptyModel = modelAt i := by
    intro i hi
    have hi' : i < (fullDomain.filter angularCheckFast).toArray.size := by rw [hsz]; exact hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
    have hget : (fullDomain.filter angularCheckFast).toArray[i]'hi' = angularDomain[i]'hi := by
      simp [hlist]
    rw [hget]
    exact (modelAt_get ⟨i, hi⟩).symm
  rw [hsz] at h
  apply List.all_eq_true.mpr
  intro i hi
  exact allRouteDomainsCheckFastAux_sound angularDomain.length _ hmodels _ cachedTarget_ofFn
    angularDomain.length (Nat.le_refl _) h i (by omega) (List.mem_range.mp hi)

private theorem allRouteDomainsCheckFast_ok : allRouteDomainsCheckFast = true := by
  native_decide

theorem allRouteDomainsCheck_ok : allRouteDomainsCheck = true :=
  allRouteDomainsCheckFast_sound allRouteDomainsCheckFast_ok

/-- The checked result for one actual generated model and its same route. -/
theorem route_domain_data (i : Fin angularDomain.length)
    (hB : 0 < (modelAt i.val).kernel.branch.B) :
    (entry (routeAt i.val).target).anchors+1 = (modelAt i.val).kernel.branch.B ∧
    ∀ u v : Fin (modelAt i.val).kernel.branch.B,
      transportedBound (modelAt i.val).kernel.branch.B hB
        ((transportAt i.val).center 0) (transportAt i.val).reflected
        (closedModelMatrix (modelAt i.val)) u v ≤
          entryMatrix (routeAt i.val).target u.val v.val := by
  have hh := List.all_eq_true.mp allRouteDomainsCheck_ok i.val (List.mem_range.mpr i.isLt)
  simp only [routeDomainCheck, dite_eq_left hB] at hh
  obtain ⟨hshape, hmatrix⟩ := Bool.and_eq_true_iff.mp hh
  exact ⟨of_decide_eq_true hshape, (transportedMatrixCheck_spec _ _ _ _ _).mp hmatrix⟩

noncomputable def targetTheta (i : Fin angularDomain.length)
    (A : AngleRealization (modelAt i.val)) (θ : Fin (modelAt i.val).kernel.branch.B → ℝ) :
    Fin ((entry (routeAt i.val).target).anchors+1) → ℝ :=
  let hB := (route_domain_data i A.boundary_pos).1
  fun j => transportedTheta (modelAt i.val).kernel.branch.B A.boundary_pos
    ((transportAt i.val).center 0) (transportAt i.val).reflected θ
    ⟨j.val,by rw [← hB]; exact j.isLt⟩

theorem targetTheta_zero (i : Fin angularDomain.length)
    (A : AngleRealization (modelAt i.val)) (θ : Fin (modelAt i.val).kernel.branch.B → ℝ) :
    targetTheta i A θ 0 = 0 :=
  transportedTheta_zero _ _ _ _ _

theorem literal_shift_lt {t : LiteralTransport} (h : t.Valid) : t.center 0 < t.B := by
  have hB : 0 < t.B := by rcases h.boundary with hh | hh | hh <;> omega
  have hh := h.outer_cycle 0 hB
  cases hr : t.reflected
  · simp only [hr, Bool.false_eq_true, ite_false, Nat.add_zero] at hh
    rw [hh]
    exact Nat.mod_lt _ hB
  · simp only [hr, ite_true, Nat.sub_zero] at hh
    rw [hh]
    exact Nat.mod_lt _ hB

/-- Every entry of the target root DBM holds for the same transported actual
angle vector. No target-domain assumption is passed in. -/
theorem target_domain_contains (i : Fin angularDomain.length)
    (A : AngleRealization (modelAt i.val)) (θ : Fin (modelAt i.val).kernel.branch.B → ℝ)
    (hθ : ∀ j, A.x j = 100000*θ j) :
    (entry (routeAt i.val).target).matrix.Contains (targetTheta i A θ) := by
  have hclosed : (closedModelMatrix (modelAt i.val)).Contains (fun j => 100000*θ j) := by
    have heq : A.x = fun j => 100000*θ j := funext hθ
    simpa only [heq] using closedModelMatrix_contains A
  have hdata := route_domain_data i A.boundary_pos
  intro u v
  let u' : Fin (modelAt i.val).kernel.branch.B := ⟨u.val,by rw [← hdata.1]; exact u.isLt⟩
  let v' : Fin (modelAt i.val).kernel.branch.B := ⟨v.val,by rw [← hdata.1]; exact v.isLt⟩
  have h := transportedBound_sound A.boundary_pos (literal_shift_lt (route_match i).valid)
    (transportAt i.val).reflected hclosed u' v'
  have hq : (transportedBound _ A.boundary_pos ((transportAt i.val).center 0)
      (transportAt i.val).reflected (closedModelMatrix (modelAt i.val)) u' v' : ℝ) ≤
      (entryMatrix (routeAt i.val).target u.val v.val : ℝ) := by
    exact_mod_cast hdata.2 u' v'
  have heq : entryMatrix (routeAt i.val).target u.val v.val =
      (entry (routeAt i.val).target).matrix u v := by
    simp only [entryMatrix,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt]
  change transportedTheta _ A.boundary_pos _ _ θ v' -
    transportedTheta _ A.boundary_pos _ _ θ u' ≤ _
  rw [heq] at hq
  exact h.trans hq

end DiskCovering.N18.Lower.Residual.Forest.CensusDomain
