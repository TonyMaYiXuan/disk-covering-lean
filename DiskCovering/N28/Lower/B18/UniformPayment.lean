module

public import DiskCovering.N28.Lower.B18.UniformCore
public import DiskCovering.N28.Lower.B18.UniformPrices
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
meta import DiskCovering.N28.Lower.B18.UniformCore
meta import DiskCovering.N28.Lower.B18.UniformPrices
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion

@[expose] public section

namespace DiskCovering.N28.Lower.B18.UniformRim
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N28.Lower.Energy.Area.Network Classification.ActualCentral
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralBarrier Geometry.FiniteComplex.FiniteBoundaryIntegral
open B16.LowDegree.ElevenShell.StarExclusion (triangleCap sharp_le_triangleCap)
open scoped BigOperators

private def anchor (i : Fin 18) : Site := ⟨i.val, by omega⟩
private def ownerSite (i : Fin 18) : Site := ⟨18+i.val, by omega⟩
private def shellSite (i : Fin 9) : Site := ⟨36+i.val, by omega⟩
private def rootSite : Site := 45

private def cycle {n : ℕ} [NeZero n] (site : Fin n → Site) : List Arc :=
  List.ofFn fun i => ⟨site i,site (i+1),1⟩

private def earArcs (i : Fin 9) : List Arc :=
  [⟨shellSite i,shellSite (i+1),-1⟩,⟨shellSite (i+1),shellSite (i+2),-1⟩,
    ⟨shellSite (i+2),shellSite i,-1⟩]

def offset (k : Fin 5) : Fin 9 := Fin.ofNat 9 k.val

private def restArcs (k : Fin 5) : List Arc :=
  cycle shellSite ++ earArcs 0 ++ (if k = 1 then [] else earArcs (offset k))

private def restCap (k : Fin 5) : ℚ :=
  if k = 1 then 96568542495/10000000000 else 7*triangleCap

private def fanSites (i : Fin 9) (j : Fin 2) : Site × Site × Site :=
  (ownerSite (even i+Fin.ofNat 18 j.val),
    ownerSite (even i+Fin.ofNat 18 (j.val+1)),shellSite i)

private def annulusSites (i : Fin 9) : Site × Site × Site :=
  (shellSite i,ownerSite (even i+2),shellSite (i+1))

private def earSites (i : Fin 9) : Site × Site × Site :=
  (shellSite i,shellSite (i+1),shellSite (i+2))

private def wheelSites (i : Fin 9) : Site × Site × Site :=
  (shellSite i,shellSite (i+1),rootSite)

private def faceAllowed (k : Fin 5) (p : Site × Site × Site) : Prop :=
  (∃ i : Fin 9, ∃ j : Fin 2, p = fanSites i j) ∨
  (∃ i : Fin 9, p = annulusSites i) ∨
  (k = 0 ∧ ∃ i : Fin 9, p = wheelSites i) ∨
  (k ≠ 0 ∧ (p = earSites 0 ∨ (k ≠ 1 ∧ p = earSites (offset k))))

private instance (k : Fin 5) (p : Site × Site × Site) : Decidable (faceAllowed k p) :=
  inferInstanceAs (Decidable ((∃ i : Fin 9, ∃ j : Fin 2, p = fanSites i j) ∨
    (∃ i : Fin 9, p = annulusSites i) ∨
    (k = 0 ∧ ∃ i : Fin 9, p = wheelSites i) ∨
    (k ≠ 0 ∧ (p = earSites 0 ∨ (k ≠ 1 ∧ p = earSites (offset k))))))

private def chargeAllowed (k : Fin 5) : Charge → Bool
  | .equalPair a b d .. => decide (∃ i : Fin 18, (a,b,d) = (anchor i,ownerSite i,ownerSite (i+1)))
  | .diagonal a .. => decide (∃ i : Fin 18, a = anchor i)
  | .face a b d .. => decide (faceAllowed k (a,b,d))
  | .lowerArea arcs .. => decide (arcs = cycle anchor)
  | .upperArea arcs _ cap => decide ((arcs = cycle ownerSite ∧ 36*triangleCap ≤ cap) ∨
      (arcs = cycle shellSite ∧ 9*triangleCap ≤ cap) ∨
      (k ≠ 0 ∧ arcs = restArcs k ∧ restCap k ≤ cap))
  | _ => false

/-- The three kinds of genuine central data for the original five prices. -/
inductive Core {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c} {A : Frame c r C}
    (L : Layout A) : Fin 5 → Prop
  | wheel (none : ∀ i, ¬ L.Ear i) : Core L 0
  | single (ear : L.Ear 0) (only : ∀ j, L.Ear j → j = 0) : Core L 1
  | pair {k : Fin 5} (far : 2 ≤ k.val) (first : L.Ear 0) (second : L.Ear (offset k)) : Core L k

private theorem Core.noEars {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c} {A : Frame c r C}
    {L : Layout A} (hc : Core L 0) : ∀ i, ¬ L.Ear i := by
  cases hc with
  | wheel h => exact h
  | pair h _ _ => omega

private theorem Core.firstEar {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c} {A : Frame c r C}
    {L : Layout A} {k : Fin 5} (hc : Core L k) (hn : k ≠ 0) : L.Ear 0 := by
  cases hc with
  | wheel _ => exact (hn rfl).elim
  | single h _ => exact h
  | pair _ h _ => exact h

private theorem Core.secondEar {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c} {A : Frame c r C}
    {L : Layout A} {k : Fin 5} (hc : Core L k) (hn : k ≠ 0) (hs : k ≠ 1) : L.Ear (offset k) := by
  cases hc with
  | wheel _ => exact (hn rfl).elim
  | single _ _ => exact (hs rfl).elim
  | pair _ _ h => exact h

noncomputable section

variable {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c} {A : Frame c r C}
variable (L : Layout A)

private def locate (s : Site) : Fin 28 :=
  if h : 18 ≤ s.val ∧ s.val < 36 then C.owner (L.owner ⟨s.val-18, by omega⟩)
  else if h : 36 ≤ s.val ∧ s.val < 45 then L.vertex ⟨s.val-36, by omega⟩
  else A.root.val

private def place (s : Site) : Point :=
  if h : s.val < 18 then C.switch (L.owner ⟨s.val,h⟩) else c (locate L s)

private theorem locate_owner (i : Fin 18) : locate L (ownerSite i) = C.owner (L.owner i) := by
  have h : 18 ≤ 18+i.val ∧ 18+i.val < 36 := by omega
  simp [locate,ownerSite,h]

private theorem locate_shell (i : Fin 9) : locate L (shellSite i) = L.vertex i := by
  have hs : 36 ≤ 36+i.val ∧ 36+i.val < 45 := by omega
  simp [locate,shellSite,hs]

private theorem locate_root : locate L rootSite = A.root.val := by
  norm_num [locate,rootSite]

private theorem place_anchor (i : Fin 18) :
    place L (anchor i) = C.switch (L.owner i) := by
  simp [place,anchor,i.isLt]

private theorem place_owner (i : Fin 18) :
    place L (ownerSite i) = c (C.owner (L.owner i)) := by
  have h : ¬18+i.val < 18 := by omega
  rw [place,dite_eq_right (show ¬(ownerSite i).val < 18 from h),locate_owner]

private theorem place_shell (i : Fin 9) : place L (shellSite i) = c (L.vertex i) := by
  have h : ¬36+i.val < 18 := by omega
  rw [place,dite_eq_right (show ¬(shellSite i).val < 18 from h),locate_shell]

private theorem original_face (hr : r ≤ upperRadius) (hd : (deepSites c).card = 1)
    {k : Fin 5} (hc : Core L k) {a b d : Site} (hp : faceAllowed k (a,b,d)) :
    ∃ f : VoronoiFace c, f.val = {locate L a,locate L b,locate L d} ∧
      18 ≤ a.val ∧ 18 ≤ b.val ∧ 18 ≤ d.val := by
  have allCenters : (∀ i, 18 ≤ (ownerSite i).val) ∧ (∀ i, 18 ≤ (shellSite i).val) ∧
      18 ≤ rootSite.val := by
    refine ⟨fun i => ?_,fun i => ?_,by decide⟩
    · change 18 ≤ 18+i.val
      omega
    · change 18 ≤ 36+i.val
      omega
  obtain ⟨ho,hs,hd'⟩ := allCenters
  have ears (i : Fin 9) (he : L.Ear i) : ∃ f : VoronoiFace c,
      f.val = {locate L (shellSite i), locate L (shellSite (i+1)), locate L (shellSite (i+2))} :=
    ⟨L.rimFace i,by simpa only [locate_shell,Layout.earLabels] using L.ear_rimFace he⟩
  rcases hp with ⟨i,j,he⟩ | ⟨i,he⟩ | ⟨rfl,i,he⟩ | ⟨hn,he | ⟨ns,he⟩⟩
  · simp only [fanSites,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    exact ⟨L.fan i j,by simpa only [locate_owner,locate_shell,Layout.vertex,
      Function.Embedding.trans_apply,Equiv.toEmbedding_apply] using L.fan_eq i j,ho _,ho _,hs _⟩
  · simp only [annulusSites,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    refine ⟨A.rim.outsideFace (L.shell i),?_,hs _,ho _,hs _⟩
    simp only [locate_owner,locate_shell,Layout.vertex,Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply,A.rim.outside_vertices,L.shell_next,L.support]
    ext j
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · simp only [wheelSites,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    refine ⟨L.rimFace i,?_,hs _,hs _,hd'⟩
    simpa only [locate_shell,locate_root] using (L.wheel_face hr hd hc.noEars i)
  · simp only [earSites,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    obtain ⟨f,hf⟩ := ears 0 (hc.firstEar hn)
    exact ⟨f,hf,hs _,hs _,hs _⟩
  · simp only [earSites,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    obtain ⟨f,hf⟩ := ears (offset k) (hc.secondEar hn ns)
    exact ⟨f,hf,hs _,hs _,hs _⟩

private theorem area_cycle {n : ℕ} [NeZero n] (site : Fin n → Site) (z : Site → Point) :
    area (cycle site) z = (∑ i, cross (z (site i)) (z (site (i+1)))) / 2 := by
  simp [area,cycle,List.map_ofFn,List.sum_ofFn]

private theorem area_append (a b : List Arc) (z : Site → Point) :
    area (a++b) z = area a z + area b z := by
  simp only [area,List.map_append,List.sum_append]
  ring

private theorem area_shell : area (cycle shellSite) (place L) = L.shellArea := by
  rw [area_cycle]
  simp only [place_shell,Layout.shellArea]

private theorem area_ear (i : Fin 9) : area (earArcs i) (place L) = -L.earArea i := by
  simp [area,earArcs,place_shell,Layout.earArea]
  ring

private theorem cap_bound (hr0 : 0 ≤ r) (hr : r ≤ upperRadius) {x : ℝ} (m : ℕ)
    (h : x ≤ (m:ℝ)*(3*Real.sqrt 3/4)*r^2) :
    x ≤ ((m*triangleCap : ℚ):ℝ)*(U:ℝ)^2 := by
  rw [Rat.cast_mul,Rat.cast_natCast]
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left sharp_le_triangleCap (by positivity))
    (pow_le_pow_left₀ hr0 hr 2) (sq_nonneg _) (by positivity))

private theorem owner_budget (h18 : C.count = 18) (hr : r ≤ upperRadius) :
    area (cycle ownerSite) (place L) ≤ ((36*triangleCap : ℚ):ℝ)*(U:ℝ)^2 := by
  have h := A.diagram.normalized
  have hhalf : r < 1/2 := hr.trans_lt (by norm_num [upperRadius,upperRadiusQ])
  have hc := Geometry.Radial.BoundaryFaceOrientation.face_count C h hhalf
  have h36 : (voronoiFaces c).card = 36 := by omega
  have hb := Classification.FaceBudget.budget C h hhalf
  rw [h36] at hb
  rw [area_cycle]
  simp only [place_owner,L.owner_next]
  let w (i : Fin C.count) := cross (c (C.owner i)) (c (C.owner (C.next i)))
  change (∑ i : Fin 18, w (L.owner i))/2 ≤ _
  rw [L.owner.sum_comp w]
  apply cap_bound h.covering.1 hr 36
  linarith only [hb]

private theorem shell_budget (h18 : C.count = 18) (hr : r ≤ upperRadius) :
    area (cycle shellSite) (place L) ≤ ((9*triangleCap : ℚ):ℝ)*(U:ℝ)^2 := by
  rw [area_shell]
  have h := L.remaining_area h18 ∅ (by simp)
  simp only [Finset.sum_empty,sub_zero,Finset.card_empty,Nat.sub_zero] at h
  exact cap_bound A.diagram.normalized.covering.1 hr 9 h

private theorem rest_budget (h18 : C.count = 18) (hr : r ≤ upperRadius)
    (hd : (deepSites c).card = 1) {k : Fin 5} (hc : Core L k) (hn : k ≠ 0) :
    area (restArcs k) (place L) ≤ (restCap k : ℝ)*(U:ℝ)^2 := by
  cases hc with
  | wheel _ => exact (hn rfl).elim
  | single ear only =>
    have e : area (restArcs 1) (place L) = L.shellArea - L.earArea 0 := by
      rw [restArcs,ite_eq_left (show (1 : Fin 5) = 1 by rfl),List.append_nil,area_append,area_shell,area_ear,
        sub_eq_add_neg]
    rw [e,restCap,ite_eq_left (show (1 : Fin 5) = 1 by rfl)]
    push_cast
    exact (L.unique_ear_area h18 hr hd ear only).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ A.diagram.normalized.covering.1 hr 2) (by positivity))
  | @pair k far first second =>
    have hk : k ≠ 1 := fun e => by subst k; omega
    have hz : (0 : Fin 9) ≠ offset k := by
      intro e
      have he := congrArg Fin.val e
      change 0 = k.val % 9 at he
      rw [Nat.mod_eq_of_lt (by omega)] at he
      omega
    have bound := L.remaining_area h18 {0,offset k} (by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact first
      · exact second)
    have hmem : (0 : Fin 9) ∉ ({offset k} : Finset (Fin 9)) := by simpa using hz
    norm_num [Finset.card_insert_of_notMem hmem,Finset.sum_insert hmem] at bound
    rw [restArcs,ite_eq_right hk,area_append,area_append,area_shell,area_ear,area_ear,restCap,ite_eq_right hk]
    apply cap_bound A.diagram.normalized.covering.1 hr 7
    linarith only [bound]

private theorem ordered_anchors (hr : r ≤ upperRadius) : Ordered (cycle anchor) (place L) := by
  let index : Fin (cycle anchor).length ≃ Fin C.count :=
    (finCongr List.length_ofFn).trans L.owner
  let next : Fin C.count ≃ Fin C.count := Equiv.ofBijective _
    ⟨C.next_injective, Finite.surjective_of_injective C.next_injective⟩
  let gap := fun i : Fin C.count => 2 * C.halfArc (C.next i)
  have hhalf : r < 1/2 := hr.trans_lt (by norm_num [upperRadius,upperRadiusQ])
  refine ⟨gap ∘ index,?_,?_,?_⟩
  · intro i
    have hp := C.halfArc_pos (C.next (index i))
    have hU : r ≤ (U:ℝ) := hr
    have hcap := (C.halfArc_le_arcsin A.diagram.normalized hhalf (C.next (index i))).trans
      (Real.arcsin_le_arcsin hU)
    exact ⟨by dsimp [gap]; linarith, by dsimp [gap]; linarith⟩
  · calc
      _ = ∑ i : Fin C.count, gap i := Equiv.sum_comp index gap
      _ = 2*Real.pi := by
        simp only [gap,←Finset.mul_sum]
        rw [show (∑ i : Fin C.count, C.halfArc (C.next i)) = ∑ i, C.halfArc i from
          Equiv.sum_comp next C.halfArc,C.halfArc_sum]
  · intro i
    let j : Fin 18 := ⟨i.val,by simpa [cycle] using i.isLt⟩
    have hrow : (cycle anchor)[i.val] = ⟨anchor j,anchor (j+1),1⟩ := by
      simp only [cycle,List.getElem_ofFn,j]
    have hij : index i = L.owner j := rfl
    rw [hrow,place_anchor,place_anchor,L.owner_next,←hij]
    let k := C.next (index i)
    rw [C.switch_eq_next_start (index i)]
    change (↑(1 : ℤ):ℝ)*cross (boundaryPoint (C.turns k.castSucc))
      (boundaryPoint (C.turns k.succ)) = Real.sin (gap (index i))
    have hgap : gap (index i) = 2*Real.pi*(C.turns k.succ-C.turns k.castSucc) := by
      unfold gap Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc k
      ring
    rw [hgap]
    simp only [Int.cast_one,one_mul,boundaryPoint,cross,mul_sub,Real.sin_sub]
    ring

private theorem physical (h18 : C.count = 18) (hr : r ≤ upperRadius)
    (hd : (deepSites c).card = 1) {k : Fin 5} (hc : Core L k) (q : Charge)
    (ok : chargeAllowed k q = true) : q.Physical (place L) := by
  let h := A.diagram.normalized
  cases q with
  | equalPair a b d x y w =>
    obtain ⟨i,he⟩ := of_decide_eq_true (p := ∃ i : Fin 18,
      (a,b,d) = (anchor i,ownerSite i,ownerSite (i+1))) ok
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    change sqDist (place L (anchor i)) (place L (ownerSite i)) =
      sqDist (place L (anchor i)) (place L (ownerSite (i+1))) ∧
      sqDist (place L (anchor i)) (place L (ownerSite i)) ≤ (U:ℝ)^2
    rw [place_anchor,place_owner,place_owner,L.owner_next]
    exact ⟨C.switch_equidistant _,(cell_distance_le h.covering (C.switch_cells _).1).trans
      (pow_le_pow_left₀ h.covering.1 hr 2)⟩
  | diagonal a w =>
    obtain ⟨i,rfl⟩ := of_decide_eq_true (p := ∃ i : Fin 18, a = anchor i) ok
    change sqNorm (place L (anchor i)) = 1
    rw [place_anchor]
    exact C.switch_unit _
  | lowerArea arcs w floor =>
    obtain rfl := of_decide_eq_true (p := arcs = cycle anchor) ok
    exact ordered_anchors L hr
  | face a b d x y z w =>
    have ha : faceAllowed k (a,b,d) := of_decide_eq_true ok
    obtain ⟨f,hf,h1,h2,h3⟩ := original_face L hr hd hc ha
    have hw := B16.LowDegree.ElevenShell.face_witness h f hf
    change ∃ p, sqDist p (place L a) = sqDist p (place L b) ∧
      sqDist p (place L a) = sqDist p (place L d) ∧ sqDist p (place L a) ≤ (U:ℝ)^2
    simp only [place,not_lt.mpr h1,not_lt.mpr h2,not_lt.mpr h3,dite_false]
    exact ⟨f.witness,hw.1,hw.2.1,hw.2.2.trans (pow_le_pow_left₀ h.covering.1 hr 2)⟩
  | upperArea arcs w cap =>
    have he := of_decide_eq_true (p := (arcs = cycle ownerSite ∧ 36*triangleCap ≤ cap) ∨
      (arcs = cycle shellSite ∧ 9*triangleCap ≤ cap) ∨
      (k ≠ 0 ∧ arcs = restArcs k ∧ restCap k ≤ cap)) ok
    have widen {a : List Arc} {b : ℚ} (hb : area a (place L) ≤ (b:ℝ)*(U:ℝ)^2)
        (hcap : b ≤ cap) : area a (place L) ≤ (cap:ℝ)*(U:ℝ)^2 :=
      hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) (sq_nonneg _))
    rcases he with ⟨rfl,hcap⟩ | ⟨rfl,hcap⟩ | ⟨hn,rfl,hcap⟩
    · exact widen (owner_budget L h18 hr) hcap
    · exact widen (shell_budget L h18 hr) hcap
    · exact widen (rest_budget L h18 hr hd hc hn) hcap
  | _ => simp only [chargeAllowed,Bool.false_eq_true] at ok

private theorem prices_geometry :
    DiskCovering.N28.Lower.B18.UniformPrices.certified.rows.all (fun row =>
      decide (∀ k : Fin 5, row.key = DiskCovering.N28.Lower.B18.UniformPrices.key k →
        row.charges.all (chargeAllowed k) = true)) = true := by
  native_decide

theorem exclude_price (h18 : C.count = 18) (hr : r ≤ upperRadius)
    (hd : (deepSites c).card = 1) (k : Fin 5) (hc : Core L k) : False := by
  have hk : DiskCovering.N28.Lower.B18.UniformPrices.key k ∈ DiskCovering.N28.Lower.B18.UniformPrices.certified.rows.map DiskCovering.N28.Lower.Energy.Area.Network.Row.key := by
    rw [DiskCovering.N28.Lower.B18.UniformPrices.certified.keys_eq]
    exact List.mem_ofFn.mpr ⟨k,rfl⟩
  obtain ⟨row,hrow,hkey⟩ := List.mem_map.mp hk
  have hcheck := of_decide_eq_true (List.all_eq_true.mp prices_geometry row hrow) k hkey
  exact DiskCovering.N28.Lower.Energy.Area.Network.excludes row (DiskCovering.N28.Lower.B18.UniformPrices.certified.checked_rows row hrow)
    (place L) (fun q hq => physical L h18 hr hd hc q (List.all_eq_true.mp hcheck q hq))

private theorem ordered_ears (i j : Fin 9) (hne : i ≠ j) (hn : j ≠ i+1) (hp : i ≠ j+1) :
    (∃ k : Fin 5, 2 ≤ k.val ∧ j = i+offset k) ∨
    (∃ k : Fin 5, 2 ≤ k.val ∧ i = j+offset k) := by
  revert i j
  decide +kernel

/-- Exclude the actual nine-shell, one-deep branch of eighteen owners when
each original shell fan advances by two owners. -/
theorem exclude_uniform (h18 : C.count = 18) (hr : r ≤ upperRadius)
    (h9 : A.rim.size = 9) (hd : (deepSites c).card = 1)
    (two : ∀ i, A.advance i = 2) : False := by
  classical
  obtain ⟨base,hbase⟩ := Layout.exists_uniform A h18 h9 two 0
  have changeCut (cut : Fin 9) : ∃ Q : Layout A, ∀ j, Q.Ear j ↔ base.Ear (j+cut) := by
    obtain ⟨Q,hQ⟩ := Layout.exists_uniform A h18 h9 two cut
    refine ⟨Q,fun j => ?_⟩
    have v (j : Fin 9) : Q.vertex j = base.vertex (j+cut) := by
      simp only [Layout.vertex,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,hQ,hbase,add_zero]
    simp only [Layout.Ear,Layout.earLabels,v]
    rw [show j+1+cut = j+cut+1 by abel, show j+2+cut = j+cut+2 by abel]
  by_cases has : ∃ i, base.Ear i
  · obtain ⟨i,hi⟩ := has
    by_cases more : ∃ j, base.Ear j ∧ j ≠ i
    · obtain ⟨j,hj,ne⟩ := more
      have avoidNext : j ≠ i+1 := fun e => base.ears_nonadjacent hi (e ▸ hj)
      have avoidPrev : i ≠ j+1 := fun e => base.ears_nonadjacent hj (e ▸ hi)
      have pair (x y : Fin 9) (hx : base.Ear x) (hy : base.Ear y)
          (k : Fin 5) (far : 2 ≤ k.val) (he : y = x+offset k) : False := by
        obtain ⟨Q,hQ⟩ := changeCut x
        have first : Q.Ear 0 := (hQ 0).mpr (by simpa using hx)
        have second : Q.Ear (offset k) := (hQ _).mpr (by simpa [he,add_comm] using hy)
        exact exclude_price Q h18 hr hd k (.pair far first second)
      rcases ordered_ears i j ne.symm avoidNext avoidPrev with ⟨k,far,he⟩ | ⟨k,far,he⟩
      · exact pair i j hi hj k far he
      · exact pair j i hj hi k far he
    · obtain ⟨Q,hQ⟩ := changeCut i
      have first : Q.Ear 0 := (hQ 0).mpr (by simpa using hi)
      have only (j : Fin 9) (hj : Q.Ear j) : j = 0 := by
        have he : j+i = i := by
          by_contra hn
          exact more ⟨j+i,(hQ j).mp hj,hn⟩
        exact add_right_cancel (he.trans (zero_add i).symm)
      exact exclude_price Q h18 hr hd 1 (.single first only)
  · exact exclude_price base h18 hr hd 0 (.wheel (fun i hi => has ⟨i,hi⟩))

end
end DiskCovering.N28.Lower.B18.UniformRim
