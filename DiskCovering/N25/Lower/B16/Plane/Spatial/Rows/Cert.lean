module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Model

@[expose] public section

/-! Compact rule-based row certificates for the spatial contraction blocks.
Each rule reconstructs a sparse `LinearCertificate.Row` deterministically from
frame metadata, sector certificates, and compact rational parameters, and a
single kernel soundness theorem proves `Replay.pays` from a `Bool` check. -/

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
open Root (radius)
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def insertTerm (p : Nat × ℚ) : List (Nat × ℚ) → List (Nat × ℚ)
  | [] => [p]
  | q :: rest => if p.1 ≤ q.1 then p :: q :: rest else q :: insertTerm p rest

private def sortTerms : List (Nat × ℚ) → List (Nat × ℚ)
  | [] => []
  | p :: rest => insertTerm p (sortTerms rest)

private def filterNonzero : List (Nat × ℚ) → List (Nat × ℚ)
  | [] => []
  | p :: rest => if p.2 == 0 then filterNonzero rest else p :: filterNonzero rest

/-- Canonical sparse row builder matching the sorted nonzero form of packed stages. -/
@[no_expose] def mkRow (terms : List (Nat × ℚ)) (upper : ℚ) : DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  ⟨(sortTerms (filterNonzero terms)).toArray, upper⟩

private noncomputable def listVal (x : Nat → ℝ) : List (Nat × ℚ) → ℝ
  | [] => 0
  | p :: rest => (p.2 : ℝ) * x p.1 + listVal x rest

private theorem value_toArray (x : Nat → ℝ) (l : List (Nat × ℚ)) :
    Contraction.Replay.value x l.toArray = listVal x l := by
  rw [Contraction.Replay.value]
  induction l with
  | nil => simp [listVal]
  | cons p rest ih =>
      rw [listVal, ← ih]
      change (∑ j : Fin (rest.length + 1), ((p :: rest).toArray[j].2 : ℝ) * x (p :: rest).toArray[j].1) =
        (p.2 : ℝ) * x p.1 + ∑ j : Fin rest.length, (rest.toArray[j].2 : ℝ) * x rest.toArray[j].1
      rw [Fin.sum_univ_succ]
      rfl

private theorem listVal_insert (x : Nat → ℝ) (p : Nat × ℚ) (l : List (Nat × ℚ)) :
    listVal x (insertTerm p l) = (p.2 : ℝ) * x p.1 + listVal x l := by
  induction l with
  | nil => simp [insertTerm, listVal]
  | cons q rest ih =>
      simp only [insertTerm]
      split_ifs
      · rfl
      · simp only [listVal, ih]
        ring

private theorem listVal_sort (x : Nat → ℝ) (l : List (Nat × ℚ)) :
    listVal x (sortTerms l) = listVal x l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
      simp only [sortTerms, listVal_insert, ih, listVal]

private theorem listVal_filter (x : Nat → ℝ) (l : List (Nat × ℚ)) :
    listVal x (filterNonzero l) = listVal x l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
      simp only [filterNonzero]
      by_cases h0 : p.2 = 0
      · simp [h0, listVal, ih]
      · have hne : (p.2 == 0) = false := beq_false_of_ne h0
        simp [hne, listVal, ih]

private theorem listVal_append (x : Nat → ℝ) (a b : List (Nat × ℚ)) :
    listVal x (a ++ b) = listVal x a + listVal x b := by
  induction a with
  | nil => simp [listVal]
  | cons p rest ih =>
      simp only [List.cons_append, listVal, ih]
      ring

private theorem mkRow_paid (x : Nat → ℝ) (terms : List (Nat × ℚ)) (upper : ℚ)
    (h : listVal x terms ≤ (upper : ℝ)) :
    Contraction.Replay.paid x (mkRow terms upper) := by
  dsimp only [Contraction.Replay.paid, mkRow]
  rw [value_toArray, listVal_sort, listVal_filter]
  exact h

private def familyMarksList : Family → List (Fin 16)
  | .seventeen => [0, 4, 6, 8, 10, 12]
  | .distinct => [0, 4, 6, 8, 10, 12, 14]
  | .paired => [0, 4, 6, 8, 10, 12, 14]

private theorem familyMarks_toFinset (g : Family) :
    (familyMarksList g).toFinset = g.gauge := by
  cases g <;> decide +kernel

private theorem familyMarks_nodup (g : Family) : (familyMarksList g).Nodup := by
  cases g <;> decide +kernel

/-- Rational constant term of `theta P g.gauge h` expressed in the 16 half-steps. -/
@[no_expose] def thetaConst (g : Family) : ℚ :=
  let ms := familyMarksList g
  ((ms.foldl (fun acc m => acc + (m.val : ℚ)) 0) / 16) / (ms.length : ℚ)

/-- Rational coefficient of `Plane.half P k` in `theta P g.gauge h`. -/
@[no_expose] def thetaCoeff (g : Family) (h k : Fin 16) : ℚ :=
  let ms := familyMarksList g
  let cnt : Nat := ms.foldl (fun acc m => if k.val < m.val then acc + 1 else acc) 0
  (if k.val < h.val then (1 : ℚ) else 0) - (cnt : ℚ) / (ms.length : ℚ)

private theorem turnSum_eq_sum {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    (P : CatalogPlacement C hB) (h : Fin 16) :
    turnSum P h.val = ∑ k : Fin 16, (if k.val < h.val then (1 : ℝ) else 0) * DiskCovering.N25.Lower.B16.Plane.half P k.val := by
  rw [turnSum]
  have h1 : (∑ k : Fin 16, (if k.val < h.val then (1 : ℝ) else 0) * DiskCovering.N25.Lower.B16.Plane.half P k.val) =
      ∑ k ∈ Finset.range 16, (if k < h.val then DiskCovering.N25.Lower.B16.Plane.half P k else 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (if k < h.val then (1 : ℝ) else 0) * DiskCovering.N25.Lower.B16.Plane.half P k) 16]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun hk => ⟨lt_trans hk h.isLt, hk⟩, fun hk => hk.2⟩

private theorem theta_affine {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    (P : CatalogPlacement C hB) (g : Family) (h : Fin 16) :
    theta P g.gauge h.val = (thetaConst g : ℝ) +
      ∑ k : Fin 16, (thetaCoeff g h k : ℝ) * DiskCovering.N25.Lower.B16.Plane.half P k.val := by
  have hmarks : g.gauge = (familyMarksList g).toFinset := (familyMarks_toFinset g).symm
  have hcard : (g.gauge.card : ℝ) = ((familyMarksList g).length : ℝ) := by
    rw [hmarks, List.toFinset_card_of_nodup (familyMarks_nodup g)]
  have hnum : (∑ j ∈ g.gauge, (j.val : ℝ) / 16) / (g.gauge.card : ℝ) = (thetaConst g : ℝ) := by
    rw [hcard, hmarks, List.sum_toFinset _ (familyMarks_nodup g)]
    cases g <;> norm_num [familyMarksList, thetaConst]
  have hsum : (∑ j ∈ g.gauge, turnSum P j.val) / (g.gauge.card : ℝ) =
      ∑ k : Fin 16, (((familyMarksList g).foldl
        (fun acc m => if k.val < m.val then acc + 1 else acc) 0 : Nat) /
        ((familyMarksList g).length : ℝ)) * DiskCovering.N25.Lower.B16.Plane.half P k.val := by
    simp_rw [turnSum_eq_sum P]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_mul, mul_div_right_comm, hcard, hmarks,
      List.sum_toFinset _ (familyMarks_nodup g)]
    congr 1
    have hcnt : ((((familyMarksList g).map (fun m : Fin 16 =>
        if k.val < m.val then (1 : ℝ) else 0)).sum)) =
        (((familyMarksList g).foldl
          (fun acc m => if k.val < m.val then acc + 1 else acc) 0 : Nat) : ℝ) := by
      cases g <;> fin_cases k <;> norm_num [familyMarksList]
    rw [hcnt]
  rw [theta, meanShift, Finset.sum_sub_distrib, sub_div, hnum, hsum, turnSum_eq_sum P h]
  have hcomb : (∑ k : Fin 16, (if k.val < h.val then (1 : ℝ) else 0) * DiskCovering.N25.Lower.B16.Plane.half P k.val) -
      (∑ k : Fin 16, (((familyMarksList g).foldl
        (fun acc m => if k.val < m.val then acc + 1 else acc) 0 : Nat) /
        ((familyMarksList g).length : ℝ)) * DiskCovering.N25.Lower.B16.Plane.half P k.val) =
      ∑ k : Fin 16, (thetaCoeff g h k : ℝ) * DiskCovering.N25.Lower.B16.Plane.half P k.val := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← sub_mul]
    congr 1
    simp only [thetaCoeff]
    split_ifs <;> simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_neg, zero_sub]
  linarith [hcomb]

private def radiusWindow (g : Family) (prior : Array Limit) (other : Limit) (v : Ray)
    (rIdx : Option Nat) : Option (ℚ × ℚ) :=
  let p := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.primitiveRadius g v
  match rIdx with
  | none => some (p.lo, p.hi)
  | some j =>
      if j < prior.size then
        let l := prior.getD j other
        if l.col == .radius v then some (max p.lo l.lo, min p.hi l.hi) else none
      else none

private def phaseWindow (g : Family) (prior : Array Limit) (other : Limit) (v : Ray)
    (pIdx : Option Nat) : Option (ℚ × ℚ) :=
  match pIdx with
  | some j =>
      if j < prior.size then
        let l := prior.getD j other
        if l.col == .phase v then some (l.lo, l.hi) else none
      else none
  | none =>
      match v with
      | .outer => if other.col == .phase .outer then some (other.lo, other.hi) else none
      | .inner h => some (g.window h)

private theorem radiusWindow_sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)
    (prior : Array Limit) (other : Limit) (ready : Ready H prior)
    (v : Ray) (rIdx : Option Nat) (lo hi : ℚ)
    (h : radiusWindow g prior other v rIdx = some (lo, hi)) :
    (lo : ℝ) ≤ v.rad (P := P) ∧ v.rad (P := P) ≤ (hi : ℝ) := by
  have hp := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.radial H v
  cases rIdx with
  | none =>
      simp only [radiusWindow, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hp
  | some j =>
      simp only [radiusWindow] at h
      split_ifs at h with hj hcol
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hpr := ready ⟨j, hj⟩
      have hcol' : prior[j].col = .radius v := eq_of_beq hcol
      change (prior[j].lo : ℝ) ≤ prior[j].col.val H ∧ prior[j].col.val H ≤ (prior[j].hi : ℝ) at hpr
      rw [hcol'] at hpr
      simp only [Contraction.Column.val] at hpr
      change ((max (DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.primitiveRadius g v).lo prior[j].lo : ℚ) : ℝ) ≤ _ ∧
        _ ≤ ((min (DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.primitiveRadius g v).hi prior[j].hi : ℚ) : ℝ)
      push_cast
      exact ⟨max_le hp.1 hpr.1, le_min hp.2 hpr.2⟩

private theorem phaseWindow_sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)
    (prior : Array Limit) (other : Limit) (ready : Ready H prior) (hother : other.contains H)
    (v : Ray) (pIdx : Option Nat) (a b : ℚ)
    (h : phaseWindow g prior other v pIdx = some (a, b)) :
    (a : ℝ) ≤ v.phase H ∧ v.phase H ≤ (b : ℝ) := by
  cases pIdx with
  | some j =>
      simp only [phaseWindow] at h
      split_ifs at h with hj hcol
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hpr := ready ⟨j, hj⟩
      have hcol' : prior[j].col = .phase v := eq_of_beq hcol
      change (prior[j].lo : ℝ) ≤ prior[j].col.val H ∧ prior[j].col.val H ≤ (prior[j].hi : ℝ) at hpr
      rw [hcol'] at hpr
      exact hpr
  | none =>
      cases v with
      | outer =>
          simp only [phaseWindow] at h
          split_ifs at h with hcol
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hcol' : other.col = .phase .outer := eq_of_beq hcol
          change (other.lo : ℝ) ≤ other.col.val H ∧ other.col.val H ≤ (other.hi : ℝ) at hother
          rw [hcol'] at hother
          exact hother
      | inner idx =>
          simp only [phaseWindow, Option.some.injEq] at h
          have hi := H.inside idx
          rw [h] at hi
          exact hi

/-- Generative rules for spatial contraction linear rows. -/
inductive Rule where
  | shellSupport (i : Fin 8) (bef : Bool) (k : Fin 112) (use7 : Bool) (ih ia ir : Nat)
  | witnessSupport (i : Fin 8) (k : Fin 112) (use7 : Bool) (ia ir : Nat)
  | sinePrice (k : Fin 26) (f : FaceId) (a b : Fin 10) (ic ia : Nat)
  | unitProj (f : FaceId) (s : Fin 10) (nx ny : ℚ) (sx sy wx wy : Nat)
  | halfProj (a b : Fin 10) (nx ny : ℚ) (ch ax ay bx by_ : Nat)
  | midpoint (f : FaceId) (a b : Fin 10) (ex ey sv tv : ℚ) (ch ax ay bx by_ wx wy : Nat)
  | sectorProduct (v : Ray) (sIdx ix iy ir ip : Nat) (pIdx : Option Nat)
  | sectorAffine (v : Ray) (sIdx : Nat) (useTheta : Bool) (ix iy ir iph : Nat)
      (rIdx pIdx : Option Nat)
  | productEnv (v : Ray) (kind : Fin 4) (ir iph ipr : Nat) (rIdx pIdx : Option Nat)
  | closedTriangle (a b c : Fin 10) (i1 i2 i3 : Nat)
  | phaseEq (h : Fin 16) (neg : Bool) (iph : Nat)

/-- Either a certified generated rule or an index into a block's manual fallback list. -/
inductive Item where
  | rule (r : Rule)
  | manual (idx : Nat)

private def termEq (cols : Array Column) (idx : Nat) (q : ℚ) (c : Column) : Bool :=
  q == 0 || cols.getD idx (.scalar 0) == c

private theorem termEq_val {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)
    (cols : Array Column) (idx : Nat) (q : ℚ) (c : Column)
    (h : termEq cols idx q c = true) :
    (q : ℝ) * coordinates H cols idx = (q : ℝ) * c.val H := by
  simp only [termEq, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hcol
  · simp
  · rw [coordinates, fastGetD_eq_array_getD, hcol]

private def halfIdx (i : Fin 8) (bef : Bool) : Fin 16 :=
  if bef then ⟨2 * ((i.val + 7) % 8) + 1, by omega⟩ else ⟨2 * i.val, by omega⟩

private def shellRay (i : Fin 8) : Ray := .inner ⟨2 * i.val, by omega⟩
private def witnessRay (i : Fin 8) : Ray := .inner ⟨2 * i.val + 1, by omega⟩

private def arcCol (inc : Fin 8) (use7 : Bool) : Column :=
  .arc (if use7 then 7 else inc)

private def sectorAt (sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector) (sIdx : Nat) : DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  sectors.getD sIdx ⟨0, 0, 0, 0, 1, 0, 0⟩

/-- Construct the exact sparse `LinearCertificate.Row` specified by a `Rule`. -/
@[no_expose] def Rule.row (g : Family) (prior : Array Limit) (other : Limit)
    (sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector) : Rule → DiskCovering.N25.Lower.Exact.LinearCertificate.Row
  | .shellSupport _ _ k _ ih ia ir =>
      let d := DiskCovering.N25.Lower.B16.Plane.Radial.entry k
      mkRow [(ih, d.turnPrice), (ia, d.arcPrice), (ir, -1)] (-d.intercept)
  | .witnessSupport _ k _ ia ir =>
      let d := DiskCovering.N25.Lower.B16.Plane.Radial.entry k
      mkRow [(ia, d.arcPrice), (ir, -1)] (-(d.intercept + 1))
  | .sinePrice k _ _ _ ic ia =>
      let d := DiskCovering.N25.Lower.B16.Plane.Chord.entry k
      mkRow [(ic, d.lengthPrice), (ia, -d.anglePrice)] d.intercept
  | .unitProj _ _ nx ny sx sy wx wy =>
      mkRow [(sx, -nx), (sy, -ny), (wx, nx), (wy, ny)] 1
  | .halfProj _ _ nx ny ch ax ay bx by_ =>
      mkRow [(ch, -2), (ax, nx), (ay, ny), (bx, -nx), (by_, -ny)] 0
  | .midpoint _ _ _ ex ey sv tv ch ax ay bx by_ wx wy =>
      mkRow [(ch, tv), (ax, -sv * ex / 2), (ay, -sv * ey / 2),
        (bx, -sv * ex / 2), (by_, -sv * ey / 2), (wx, sv * ex), (wy, sv * ey)] 1
  | .sectorProduct _ sIdx ix iy ir ip _ =>
      let s := sectorAt sectors sIdx
      mkRow [(ix, -s.x), (iy, -s.y), (ir, Contraction.AngularSector.intercept s),
        (ip, Contraction.AngularSector.slope s)] (32 / 10 ^ 8)
  | .sectorAffine v sIdx useTheta ix iy ir iph rIdx _ =>
      let s := sectorAt sectors sIdx
      let sl := Contraction.AngularSector.slope s
      let ic := Contraction.AngularSector.intercept s
      let mn := min s.first s.last
      let r0 := (radiusWindow g prior other v rIdx).map Prod.fst |>.getD 0
      let baseRhs := -r0 * (ic - mn) + 32 / 10 ^ 8
      if useTheta then
        match v with
        | .inner h =>
            let hTerms := (List.finRange 16).map fun k => (k.val, r0 * sl * thetaCoeff g h k)
            mkRow ([(ix, -s.x), (iy, -s.y), (ir, mn)] ++ hTerms) (baseRhs - r0 * sl * thetaConst g)
        | .outer => mkRow [] 0
      else
        mkRow [(ix, -s.x), (iy, -s.y), (ir, mn), (iph, r0 * sl)] baseRhs
  | .productEnv v kind ir iph ipr rIdx pIdx =>
      let (l, h) := (radiusWindow g prior other v rIdx).getD (0, 0)
      let (a, b) := (phaseWindow g prior other v pIdx).getD (0, 0)
      match kind.val with
      | 0 => mkRow [(ir, a), (iph, l), (ipr, -1)] (l * a)
      | 1 => mkRow [(ir, b), (iph, h), (ipr, -1)] (h * b)
      | 2 => mkRow [(ir, -a), (iph, -h), (ipr, 1)] (-h * a)
      | _ => mkRow [(ir, -b), (iph, -l), (ipr, 1)] (-l * b)
  | .closedTriangle _ _ _ i1 i2 i3 =>
      mkRow [(i1, 1), (i2, 1), (i3, 1)] 1
  | .phaseEq h neg iph =>
      let sgn : ℚ := if neg then -1 else 1
      let hTerms := (List.finRange 16).map fun k => (k.val, sgn * thetaCoeff g h k)
      mkRow (hTerms ++ [(iph, -sgn)]) (-sgn * thetaConst g)

/-- Pure Boolean side-condition check guaranteeing soundness of a `Rule`. -/
@[no_expose] def Rule.check (cols : Array Column) (prior : Array Limit) (other : Limit)
    (g : Family) (sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector) : Rule → Bool
  | .shellSupport i bef k use7 ih ia ir =>
      let d := DiskCovering.N25.Lower.B16.Plane.Radial.entry k
      let inc := Classification.B16CandidateSource.CatalogPlacement.incident i bef
      (!use7 || (decide (g ≠ .distinct) && inc == 0)) &&
      termEq cols ih d.turnPrice (.half (halfIdx i bef)) &&
      termEq cols ia d.arcPrice (arcCol inc use7) &&
      (cols.getD ir (.scalar 0) == .radius (shellRay i))
  | .witnessSupport i k use7 ia ir =>
      let d := DiskCovering.N25.Lower.B16.Plane.Radial.entry k
      (!use7 || (decide (g ≠ .distinct) && i == 0)) &&
      termEq cols ia d.arcPrice (arcCol i use7) &&
      (cols.getD ir (.scalar 0) == .radius (witnessRay i))
  | .sinePrice _ f a b ic ia =>
      decide (f.sees g a ∧ f.sees g b) &&
      (cols.getD ic (.scalar 0) == .chord a b) &&
      (cols.getD ia (.scalar 0) == .angle a b)
  | .unitProj f s nx ny sx sy wx wy =>
      decide (f.sees g s ∧ nx * nx + ny * ny ≤ 1) &&
      termEq cols sx (-nx) (.x (.site s)) &&
      termEq cols sy (-ny) (.y (.site s)) &&
      termEq cols wx nx (.x (.witness f)) &&
      termEq cols wy ny (.y (.witness f))
  | .halfProj a b nx ny ch ax ay bx by_ =>
      decide (nx * nx + ny * ny ≤ 1) &&
      (cols.getD ch (.scalar 0) == .chord a b || cols.getD ch (.scalar 0) == .chord b a) &&
      termEq cols ax nx (.x (.site a)) &&
      termEq cols ay ny (.y (.site a)) &&
      termEq cols bx (-nx) (.x (.site b)) &&
      termEq cols by_ (-ny) (.y (.site b))
  | .midpoint f a b ex ey sv tv ch ax ay bx by_ wx wy =>
      decide (f.sees g a ∧ f.sees g b ∧ ex * ex + ey * ey ≤ 1 ∧ sv * sv + tv * tv ≤ 1) &&
      (tv == 0 || cols.getD ch (.scalar 0) == .chord a b || cols.getD ch (.scalar 0) == .chord b a) &&
      termEq cols ax (-sv * ex / 2) (.x (.site a)) &&
      termEq cols ay (-sv * ey / 2) (.y (.site a)) &&
      termEq cols bx (-sv * ex / 2) (.x (.site b)) &&
      termEq cols by_ (-sv * ey / 2) (.y (.site b)) &&
      termEq cols wx (sv * ex) (.x (.witness f)) &&
      termEq cols wy (sv * ey) (.y (.witness f))
  | .sectorProduct v sIdx ix iy ir ip pIdx =>
      if sIdx < sectors.size then
        let s := sectorAt sectors sIdx
        match phaseWindow g prior other v pIdx with
        | none => false
        | some (a, b) =>
            decide (s.lo ≤ a ∧ b ≤ s.hi) &&
            termEq cols ix (-s.x) (.x v.knot) &&
            termEq cols iy (-s.y) (.y v.knot) &&
            termEq cols ir (Contraction.AngularSector.intercept s) (.radius v) &&
            termEq cols ip (Contraction.AngularSector.slope s) (.product v)
      else false
  | .sectorAffine v sIdx useTheta ix iy ir iph rIdx pIdx =>
      if sIdx < sectors.size then
        let s := sectorAt sectors sIdx
        let sl := Contraction.AngularSector.slope s
        let mn := min s.first s.last
        match radiusWindow g prior other v rIdx, phaseWindow g prior other v pIdx with
        | some (r0, _), some (a, b) =>
            decide (s.lo ≤ a ∧ b ≤ s.hi) &&
            termEq cols ix (-s.x) (.x v.knot) &&
            termEq cols iy (-s.y) (.y v.knot) &&
            termEq cols ir mn (.radius v) &&
            if useTheta then
              match v with
              | .inner h =>
                  (List.finRange 16).all fun k =>
                    termEq cols k.val (r0 * sl * thetaCoeff g h k) (.half k)
              | .outer => false
            else
              termEq cols iph (r0 * sl) (.phase v)
        | _, _ => false
      else false
  | .productEnv v _ ir iph ipr rIdx pIdx =>
      (radiusWindow g prior other v rIdx).isSome &&
      (phaseWindow g prior other v pIdx).isSome &&
      (cols.getD ir (.scalar 0) == .radius v) &&
      (cols.getD iph (.scalar 0) == .phase v) &&
      (cols.getD ipr (.scalar 0) == .product v)
  | .closedTriangle a b c i1 i2 i3 =>
      decide (DiskCovering.N25.Lower.B16.Plane.Faces.Listed g.core (decide (g ≠ .distinct)) a b c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) &&
      (cols.getD i1 (.scalar 0) == .angle a b || cols.getD i1 (.scalar 0) == .angle b a) &&
      (cols.getD i2 (.scalar 0) == .angle b c || cols.getD i2 (.scalar 0) == .angle c b) &&
      (cols.getD i3 (.scalar 0) == .angle c a || cols.getD i3 (.scalar 0) == .angle a c)
  | .phaseEq h neg iph =>
      let sgn : ℚ := if neg then -1 else 1
      (cols.getD iph (.scalar 0) == .phase (.inner h)) &&
      (List.finRange 16).all fun k =>
        termEq cols k.val (sgn * thetaCoeff g h k) (.half k)

private theorem endpointHalf_eq {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    (P : CatalogPlacement C hB) (i : Fin 8) (bef : Bool) :
    P.endpointHalf i bef = DiskCovering.N25.Lower.B16.Plane.half P (halfIdx i bef).val := by
  cases bef <;> fin_cases i <;>
    simp [Classification.B16CandidateSource.CatalogPlacement.endpointHalf, halfIdx, DiskCovering.N25.Lower.B16.Plane.half, shellSlot, previousShell]

private theorem endpointRadius_eq {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    (P : CatalogPlacement C hB) (i : Fin 8) :
    P.endpointRadius i = (shellRay i).rad (P := P) := by
  fin_cases i <;>
    simp [Classification.B16CandidateSource.CatalogPlacement.endpointRadius, shellRay, Contraction.Ray.rad, DiskCovering.N25.Lower.B16.Plane.Short.radiusAt, node, shellSlot, U]

private theorem witnessRadius_eq {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    (P : CatalogPlacement C hB) (i : Fin 8) :
    length (P.outside i).witness / U = (witnessRay i).rad (P := P) := by
  fin_cases i <;>
    simp [witnessRay, Contraction.Ray.rad, DiskCovering.N25.Lower.B16.Plane.Short.radiusAt, node, shellSlot]

private theorem listVal_finRange_half {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)
    (cols : Array Column) (f : Fin 16 → ℚ)
    (h : (List.finRange 16).all (fun k => termEq cols k.val (f k) (.half k)) = true) :
    listVal (coordinates H cols) ((List.finRange 16).map fun k => (k.val, f k)) =
      ∑ k : Fin 16, (f k : ℝ) * DiskCovering.N25.Lower.B16.Plane.half P k.val := by
  have hall : ∀ l : List (Fin 16),
      l.all (fun k => termEq cols k.val (f k) (.half k)) = true →
      listVal (coordinates H cols) (l.map fun k => (k.val, f k)) =
        (l.map fun k => (f k : ℝ) * DiskCovering.N25.Lower.B16.Plane.half P k.val).sum := by
    intro l hl
    induction l with
    | nil => rfl
    | cons k rest ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hl
        simp only [List.map_cons, listVal, List.sum_cons, ih hl.2]
        rw [termEq_val H cols k.val (f k) (.half k) hl.1]
        rfl
  rw [hall _ h, ← Fin.sum_univ_def]

private theorem Rule.sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)
    (cols : Array Column) (prior : Array Limit) (other : Limit)
    (sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector)
    (ready : Ready H prior) (hother : other.contains H)
    (hsec : ∀ i : Fin sectors.size, (sectors[i]).check = true)
    (r : Rule) (ok : r.check cols prior other g sectors = true) :
    Contraction.Replay.paid (coordinates H cols) (r.row g prior other sectors) := by
  cases r with
  | shellSupport i bef k use7 ih ia ir =>
      simp only [Rule.check, Bool.and_eq_true, beq_iff_eq] at ok
      rcases ok with ⟨⟨⟨hu7, hih⟩, hia⟩, hir⟩
      apply mkRow_paid
      simp only [listVal, add_zero]
      rw [termEq_val H cols ih _ _ hih, termEq_val H cols ia _ _ hia]
      rw [coordinates, fastGetD_eq_array_getD, hir]
      have hss := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P i bef k
      dsimp only at hss
      have harc : (arcCol (Classification.B16CandidateSource.CatalogPlacement.incident i bef) use7).val H =
          P.arc (Classification.B16CandidateSource.CatalogPlacement.incident i bef) := by
        cases use7 with
        | false => rfl
        | true =>
            simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq] at hu7
            simp only [arcCol, ite_true, Contraction.Column.val, hu7.2]
            exact Contraction.Owner.arc_eq H hu7.1
      rw [harc]
      simp only [Contraction.Column.val, ← endpointHalf_eq P i bef, ← endpointRadius_eq P i]
      push_cast
      linarith only [hss]
  | witnessSupport i k use7 ia ir =>
      simp only [Rule.check, Bool.and_eq_true, beq_iff_eq] at ok
      rcases ok with ⟨⟨hu7, hia⟩, hir⟩
      apply mkRow_paid
      simp only [listVal, add_zero]
      rw [termEq_val H cols ia _ _ hia, coordinates, fastGetD_eq_array_getD, hir]
      have hws := DiskCovering.N25.Lower.B16.Plane.Entrance.witness_support P i k
      dsimp only at hws
      have harc : (arcCol i use7).val H = P.arc i := by
        cases use7 with
        | false => rfl
        | true =>
            simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq] at hu7
            simp only [arcCol, ite_true, Contraction.Column.val, hu7.2]
            exact Contraction.Owner.arc_eq H hu7.1
      rw [harc]
      simp only [Contraction.Column.val, ← witnessRadius_eq P i]
      push_cast
      linarith only [hws]
  | sinePrice k f a b ic ia =>
      simp only [Rule.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      rcases ok with ⟨⟨⟨ha, hb⟩, hic⟩, hia⟩
      apply mkRow_paid
      simp only [listVal, add_zero, coordinates, fastGetD_eq_array_getD, hic, hia, Contraction.Column.val]
      have hs := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P k (chord_box H f a b ha hb)
      push_cast
      linarith only [hs]
  | unitProj f s nx ny sx sy wx wy =>
      simp only [Rule.check, Bool.and_eq_true, decide_eq_true_eq] at ok
      rcases ok with ⟨⟨⟨⟨⟨hsees, hsq⟩, hsx⟩, hsy⟩, hwx⟩, hwy⟩
      apply mkRow_paid
      simp only [listVal, add_zero]
      rw [termEq_val H cols sx _ _ hsx, termEq_val H cols sy _ _ hsy,
        termEq_val H cols wx _ _ hwx, termEq_val H cols wy _ _ hwy]
      simp only [Contraction.Column.val]
      have hsqR : sqNorm ((nx : ℝ), (ny : ℝ)) ≤ 1 := by
        simp only [sqNorm]
        have : ((nx * nx + ny * ny : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hsq
        push_cast at this
        nlinarith only [this]
      have hu := unit_projection (point H (.witness f)) (point H (.site s)) ((nx : ℝ), (ny : ℝ))
        hsqR (rod H f s hsees)
      dsimp only [dot, vsub] at hu
      push_cast
      linarith only [hu]
  | halfProj a b nx ny ch ax ay bx by_ =>
      simp only [Rule.check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at ok
      rcases ok with ⟨⟨⟨⟨⟨hsq, hch⟩, hax⟩, hay⟩, hbx⟩, hby⟩
      apply mkRow_paid
      simp only [listVal, add_zero]
      rw [termEq_val H cols ax _ _ hax, termEq_val H cols ay _ _ hay,
        termEq_val H cols bx _ _ hbx, termEq_val H cols by_ _ _ hby]
      have hchV : coordinates H cols ch = DiskCovering.N25.Lower.B16.Plane.Faces.chord P a b := by
        rw [coordinates, fastGetD_eq_array_getD]
        rcases hch with hc | hc
        · rw [hc]; rfl
        · rw [hc]; exact (DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P a b).symm
      rw [hchV]
      simp only [Contraction.Column.val]
      have hsqR : sqNorm ((nx : ℝ), (ny : ℝ)) ≤ 1 := by
        simp only [sqNorm]
        have : ((nx * nx + ny * ny : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hsq
        push_cast at this
        nlinarith only [this]
      have hh := half_projection H ((nx : ℝ), (ny : ℝ)) hsqR a b
      dsimp only [dot, vsub] at hh
      push_cast
      linarith only [hh]
  | midpoint f a b ex ey sv tv ch ax ay bx by_ wx wy =>
      simp only [Rule.check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at ok
      rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb, hesq, hst⟩, hch⟩, hax⟩, hay⟩, hbx⟩, hby⟩, hwx⟩, hwy⟩
      apply mkRow_paid
      simp only [listVal, add_zero]
      rw [termEq_val H cols ax _ _ hax, termEq_val H cols ay _ _ hay,
        termEq_val H cols bx _ _ hbx, termEq_val H cols by_ _ _ hby,
        termEq_val H cols wx _ _ hwx, termEq_val H cols wy _ _ hwy]
      have hchT : (tv : ℝ) * coordinates H cols ch = (tv : ℝ) * DiskCovering.N25.Lower.B16.Plane.Faces.chord P a b := by
        rcases hch with (rfl | hc) | hc
        · simp
        · rw [coordinates, fastGetD_eq_array_getD, hc]; rfl
        · rw [coordinates, fastGetD_eq_array_getD, hc]; exact congrArg _ (DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P a b).symm
      rw [hchT]
      simp only [Contraction.Column.val]
      have hesqR : sqNorm ((ex : ℝ), (ey : ℝ)) ≤ 1 := by
        simp only [sqNorm]
        have : ((ex * ex + ey * ey : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hesq
        push_cast at this
        nlinarith only [this]
      have hstR : (sv : ℝ) ^ 2 + (tv : ℝ) ^ 2 ≤ 1 := by
        have : ((sv * sv + tv * tv : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hst
        push_cast at this
        nlinarith only [this]
      have hm := DiskCovering.N25.Lower.B16.Plane.Contraction.midpoint H f a b ha hb ((ex : ℝ), (ey : ℝ)) (sv : ℝ) (tv : ℝ) hesqR hstR
      dsimp only [dot, midOffset] at hm
      push_cast
      linarith only [hm]
  | sectorProduct v sIdx ix iy ir ip pIdx =>
      simp only [Rule.check] at ok
      split_ifs at ok with hsIdx
      cases hpw : phaseWindow g prior other v pIdx with
      | none => simp [hpw] at ok
      | some ab =>
          rcases ab with ⟨a, b⟩
          simp only [hpw, Bool.and_eq_true, decide_eq_true_eq] at ok
          rcases ok with ⟨⟨⟨⟨⟨hlo, hhi⟩, hix⟩, hiy⟩, hir⟩, hip⟩
          apply mkRow_paid
          simp only [listVal, add_zero]
          rw [termEq_val H cols ix _ _ hix, termEq_val H cols iy _ _ hiy,
            termEq_val H cols ir _ _ hir, termEq_val H cols ip _ _ hip]
          simp only [Contraction.Column.val]
          have hget : sectorAt sectors sIdx = sectors[sIdx] := by
            simp [sectorAt, Array.getD, hsIdx]
          have hchk : (sectorAt sectors sIdx).check = true := by
            rw [hget]; exact hsec ⟨sIdx, hsIdx⟩
          have hph := phaseWindow_sound H prior other ready hother v pIdx a b hpw
          have hrange : ((sectorAt sectors sIdx).lo : ℝ) ≤ v.phase H ∧
              v.phase H ≤ ((sectorAt sectors sIdx).hi : ℝ) :=
            ⟨(Rat.cast_le.mpr hlo).trans hph.1, hph.2.trans (Rat.cast_le.mpr hhi)⟩
          have hsp := Contraction.AngularSector.product H v (sectorAt sectors sIdx) hchk hrange
          push_cast
          linarith only [hsp]
  | sectorAffine v sIdx useTheta ix iy ir iph rIdx pIdx =>
      simp only [Rule.check] at ok
      by_cases hsIdx : sIdx < sectors.size
      · simp only [hsIdx, ↓reduceIte] at ok
        cases hrw : radiusWindow g prior other v rIdx with
        | none => simp [hrw] at ok
        | some rlh =>
            rcases rlh with ⟨r0, r1⟩
            cases hpw : phaseWindow g prior other v pIdx with
            | none => simp [hrw, hpw] at ok
            | some ab =>
                rcases ab with ⟨a, b⟩
                simp only [hrw, hpw, Bool.and_eq_true, decide_eq_true_eq] at ok
                rcases ok with ⟨⟨⟨⟨⟨hlo, hhi⟩, hix⟩, hiy⟩, hir⟩, htail⟩
                have hget : sectorAt sectors sIdx = sectors[sIdx] := by
                  simp [sectorAt, Array.getD, hsIdx]
                have hchk : (sectorAt sectors sIdx).check = true := by
                  rw [hget]; exact hsec ⟨sIdx, hsIdx⟩
                have hr := radiusWindow_sound H prior other ready v rIdx r0 r1 hrw
                have hph := phaseWindow_sound H prior other ready hother v pIdx a b hpw
                have hrange : ((sectorAt sectors sIdx).lo : ℝ) ≤ v.phase H ∧
                    v.phase H ≤ ((sectorAt sectors sIdx).hi : ℝ) :=
                  ⟨(Rat.cast_le.mpr hlo).trans hph.1, hph.2.trans (Rat.cast_le.mpr hhi)⟩
                have hsa := Contraction.AngularSector.affine H v (sectorAt sectors sIdx) hchk hr.1 hrange
                cases useTheta with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at htail
                    simp only [Rule.row, hrw, Option.map_some, Option.getD_some, Bool.false_eq_true,
                      ↓reduceIte]
                    apply mkRow_paid
                    simp only [listVal, add_zero]
                    rw [termEq_val H cols ix _ _ hix, termEq_val H cols iy _ _ hiy,
                      termEq_val H cols ir _ _ hir, termEq_val H cols iph _ _ htail]
                    simp only [Contraction.Column.val]
                    push_cast at hsa ⊢
                    linarith only [hsa]
                | true =>
                    simp only [↓reduceIte] at htail
                    cases v with
                    | outer => simp at htail
                    | inner h =>
                        simp only [Rule.row, hrw, Option.map_some, Option.getD_some, ↓reduceIte]
                        apply mkRow_paid
                        rw [listVal_append]
                        simp only [listVal, add_zero]
                        rw [termEq_val H cols ix _ _ hix, termEq_val H cols iy _ _ hiy,
                          termEq_val H cols ir _ _ hir, listVal_finRange_half H cols _ htail]
                        simp only [Contraction.Column.val]
                        have hta := theta_affine P g h
                        change (theta P g.gauge h.val) = _ at hta
                        have hphEq : (Ray.inner h).phase H = theta P g.gauge h.val := rfl
                        rw [hphEq, hta] at hsa
                        have hdist : (∑ k : Fin 16,
                            ((r0 * Contraction.AngularSector.slope (sectorAt sectors sIdx) * thetaCoeff g h k : ℚ) : ℝ) *
                              DiskCovering.N25.Lower.B16.Plane.half P k.val) =
                            (r0 : ℝ) * (Contraction.AngularSector.slope (sectorAt sectors sIdx) : ℝ) *
                              ∑ k : Fin 16, (thetaCoeff g h k : ℝ) * DiskCovering.N25.Lower.B16.Plane.half P k.val := by
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro k _
                          push_cast
                          ring
                        rw [hdist]
                        push_cast at hsa ⊢
                        linarith only [hsa]
      · simp [hsIdx] at ok
  | productEnv v kind ir iph ipr rIdx pIdx =>
      simp only [Rule.check, Bool.and_eq_true, beq_iff_eq] at ok
      rcases ok with ⟨⟨⟨⟨hrSome, hpSome⟩, hir⟩, hiph⟩, hipr⟩
      cases hrw : radiusWindow g prior other v rIdx with
      | none => simp [hrw] at hrSome
      | some lh =>
          rcases lh with ⟨l, h⟩
          cases hpw : phaseWindow g prior other v pIdx with
          | none => simp [hpw] at hpSome
          | some ab =>
              rcases ab with ⟨a, b⟩
              have hr := radiusWindow_sound H prior other ready v rIdx l h hrw
              have hp := phaseWindow_sound H prior other ready hother v pIdx a b hpw
              simp only [Rule.row, hrw, hpw, Option.getD_some]
              fin_cases kind
              · apply mkRow_paid
                simp only [listVal, add_zero, coordinates, fastGetD_eq_array_getD, hir, hiph, hipr,
                  Contraction.Column.val]
                push_cast
                nlinarith only [mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hp.1)]
              · apply mkRow_paid
                simp only [listVal, add_zero, coordinates, fastGetD_eq_array_getD, hir, hiph, hipr,
                  Contraction.Column.val]
                push_cast
                nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hp.2)]
              · apply mkRow_paid
                simp only [listVal, add_zero, coordinates, fastGetD_eq_array_getD, hir, hiph, hipr,
                  Contraction.Column.val]
                push_cast
                nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hp.1)]
              · apply mkRow_paid
                simp only [listVal, add_zero, coordinates, fastGetD_eq_array_getD, hir, hiph, hipr,
                  Contraction.Column.val]
                push_cast
                nlinarith only [mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hp.2)]
  | closedTriangle a b c i1 i2 i3 =>
      simp only [Rule.check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at ok
      rcases ok with ⟨⟨⟨⟨hlist, hab, hac, hbc⟩, h1⟩, h2⟩, h3⟩
      apply mkRow_paid
      simp only [listVal, add_zero]
      have hv1 : coordinates H cols i1 = DiskCovering.N25.Lower.B16.Plane.Faces.angle P a b := by
        rw [coordinates, fastGetD_eq_array_getD]
        rcases h1 with hc | hc
        · rw [hc]; rfl
        · rw [hc]; exact (DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P a b).symm
      have hv2 : coordinates H cols i2 = DiskCovering.N25.Lower.B16.Plane.Faces.angle P b c := by
        rw [coordinates, fastGetD_eq_array_getD]
        rcases h2 with hc | hc
        · rw [hc]; rfl
        · rw [hc]; exact (DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P b c).symm
      have hv3 : coordinates H cols i3 = DiskCovering.N25.Lower.B16.Plane.Faces.angle P c a := by
        rw [coordinates, fastGetD_eq_array_getD]
        rcases h3 with hc | hc
        · rw [hc]; rfl
        · rw [hc]; exact (DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P c a).symm
      rw [hv1, hv2, hv3]
      have ht := closed_triangle H hlist hab hac hbc
      push_cast
      linarith only [ht]
  | phaseEq h neg iph =>
      simp only [Rule.check, Bool.and_eq_true, beq_iff_eq] at ok
      rcases ok with ⟨hiph, hterms⟩
      apply mkRow_paid
      rw [listVal_append]
      simp only [listVal, add_zero, coordinates, fastGetD_eq_array_getD, hiph, Contraction.Column.val]
      rw [listVal_finRange_half H cols _ hterms]
      have hta := theta_affine P g h
      have hphEq : (Ray.inner h).phase H = theta P g.gauge h.val := rfl
      rw [hphEq, hta]
      cases neg with
      | false =>
          have hsum : (∑ k : Fin 16, (((1 : ℚ) * thetaCoeff g h k : ℚ) : ℝ) * DiskCovering.N25.Lower.B16.Plane.half P k.val) =
              ∑ k : Fin 16, (thetaCoeff g h k : ℝ) * DiskCovering.N25.Lower.B16.Plane.half P k.val := by
            apply Finset.sum_congr rfl; intro k _; simp
          simp only [Bool.false_eq_true, ite_false] at hsum ⊢
          rw [hsum]
          push_cast
          linarith
      | true =>
          have hsum : (∑ k : Fin 16, (((-1 : ℚ) * thetaCoeff g h k : ℚ) : ℝ) * DiskCovering.N25.Lower.B16.Plane.half P k.val) =
              -(∑ k : Fin 16, (thetaCoeff g h k : ℝ) * DiskCovering.N25.Lower.B16.Plane.half P k.val) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro k _; push_cast; ring
          simp only [ite_true] at hsum ⊢
          rw [hsum]
          push_cast
          linarith

/-! ### CompactData decoders for `Rule` and `Item` -/

private def readRat : Exact.Certificate.CompactStream.Reader ℚ := fun c => do
  let (n, c) ← Exact.Certificate.CompactStream.readInt c
  if n = 0 then return (0, c)
  else
    let (d, c) ← Exact.Certificate.CompactStream.readNat c
    if d = 0 then none else return ((n : ℚ) / (d : ℚ), c)

private def readBool : Exact.Certificate.CompactStream.Reader Bool := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if v = 0 then return (false, c)
  else if v = 1 then return (true, c)
  else none

private def readFin (n : Nat) : Exact.Certificate.CompactStream.Reader (Fin n) := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if h : v < n then return (⟨v, h⟩, c) else none

private def readFaceId : Exact.Certificate.CompactStream.Reader FaceId := fun c => do
  let (k, c) ← Exact.Certificate.CompactStream.readNat c
  let (i, c) ← readFin 8 c
  if k = 0 then return (.central i, c)
  else if k = 1 then return (.outer i, c)
  else none

private def readRay : Exact.Certificate.CompactStream.Reader Ray := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if h : v < 16 then return (.inner ⟨v, h⟩, c)
  else if v = 16 then return (.outer, c)
  else none

private def readOptNat : Exact.Certificate.CompactStream.Reader (Option Nat) := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readInt c
  if v < 0 then return (none, c) else return (some v.toNat, c)

private def readItem : Exact.Certificate.CompactStream.Reader Item := fun c => do
  let (tag, c) ← Exact.Certificate.CompactStream.readNat c
  match tag with
  | 0 =>
      let (idx, c) ← Exact.Certificate.CompactStream.readNat c
      return (.manual idx, c)
  | 1 =>
      let (i, c) ← readFin 8 c
      let (bef, c) ← readBool c
      let (k, c) ← readFin 112 c
      let (u7, c) ← readBool c
      let (ih, c) ← Exact.Certificate.CompactStream.readNat c
      let (ia, c) ← Exact.Certificate.CompactStream.readNat c
      let (ir, c) ← Exact.Certificate.CompactStream.readNat c
      return (.rule (.shellSupport i bef k u7 ih ia ir), c)
  | 2 =>
      let (i, c) ← readFin 8 c
      let (k, c) ← readFin 112 c
      let (u7, c) ← readBool c
      let (ia, c) ← Exact.Certificate.CompactStream.readNat c
      let (ir, c) ← Exact.Certificate.CompactStream.readNat c
      return (.rule (.witnessSupport i k u7 ia ir), c)
  | 3 =>
      let (k, c) ← readFin 26 c
      let (f, c) ← readFaceId c
      let (a, c) ← readFin 10 c
      let (b, c) ← readFin 10 c
      let (ic, c) ← Exact.Certificate.CompactStream.readNat c
      let (ia, c) ← Exact.Certificate.CompactStream.readNat c
      return (.rule (.sinePrice k f a b ic ia), c)
  | 4 =>
      let (f, c) ← readFaceId c
      let (s, c) ← readFin 10 c
      let (nx, c) ← readRat c
      let (ny, c) ← readRat c
      let (sx, c) ← Exact.Certificate.CompactStream.readNat c
      let (sy, c) ← Exact.Certificate.CompactStream.readNat c
      let (wx, c) ← Exact.Certificate.CompactStream.readNat c
      let (wy, c) ← Exact.Certificate.CompactStream.readNat c
      return (.rule (.unitProj f s nx ny sx sy wx wy), c)
  | 5 =>
      let (a, c) ← readFin 10 c
      let (b, c) ← readFin 10 c
      let (nx, c) ← readRat c
      let (ny, c) ← readRat c
      let (ch, c) ← Exact.Certificate.CompactStream.readNat c
      let (ax, c) ← Exact.Certificate.CompactStream.readNat c
      let (ay, c) ← Exact.Certificate.CompactStream.readNat c
      let (bx, c) ← Exact.Certificate.CompactStream.readNat c
      let (by_, c) ← Exact.Certificate.CompactStream.readNat c
      return (.rule (.halfProj a b nx ny ch ax ay bx by_), c)
  | 6 =>
      let (f, c) ← readFaceId c
      let (a, c) ← readFin 10 c
      let (b, c) ← readFin 10 c
      let (ex, c) ← readRat c
      let (ey, c) ← readRat c
      let (sv, c) ← readRat c
      let (tv, c) ← readRat c
      let (ch, c) ← Exact.Certificate.CompactStream.readNat c
      let (ax, c) ← Exact.Certificate.CompactStream.readNat c
      let (ay, c) ← Exact.Certificate.CompactStream.readNat c
      let (bx, c) ← Exact.Certificate.CompactStream.readNat c
      let (by_, c) ← Exact.Certificate.CompactStream.readNat c
      let (wx, c) ← Exact.Certificate.CompactStream.readNat c
      let (wy, c) ← Exact.Certificate.CompactStream.readNat c
      return (.rule (.midpoint f a b ex ey sv tv ch ax ay bx by_ wx wy), c)
  | 7 =>
      let (v, c) ← readRay c
      let (sIdx, c) ← Exact.Certificate.CompactStream.readNat c
      let (ix, c) ← Exact.Certificate.CompactStream.readNat c
      let (iy, c) ← Exact.Certificate.CompactStream.readNat c
      let (ir, c) ← Exact.Certificate.CompactStream.readNat c
      let (ip, c) ← Exact.Certificate.CompactStream.readNat c
      let (pIdx, c) ← readOptNat c
      return (.rule (.sectorProduct v sIdx ix iy ir ip pIdx), c)
  | 8 =>
      let (v, c) ← readRay c
      let (sIdx, c) ← Exact.Certificate.CompactStream.readNat c
      let (uTh, c) ← readBool c
      let (ix, c) ← Exact.Certificate.CompactStream.readNat c
      let (iy, c) ← Exact.Certificate.CompactStream.readNat c
      let (ir, c) ← Exact.Certificate.CompactStream.readNat c
      let (iph, c) ← Exact.Certificate.CompactStream.readNat c
      let (rIdx, c) ← readOptNat c
      let (pIdx, c) ← readOptNat c
      return (.rule (.sectorAffine v sIdx uTh ix iy ir iph rIdx pIdx), c)
  | 9 =>
      let (v, c) ← readRay c
      let (kind, c) ← readFin 4 c
      let (ir, c) ← Exact.Certificate.CompactStream.readNat c
      let (iph, c) ← Exact.Certificate.CompactStream.readNat c
      let (ipr, c) ← Exact.Certificate.CompactStream.readNat c
      let (rIdx, c) ← readOptNat c
      let (pIdx, c) ← readOptNat c
      return (.rule (.productEnv v kind ir iph ipr rIdx pIdx), c)
  | 10 =>
      let (a, c) ← readFin 10 c
      let (b, c) ← readFin 10 c
      let (cc, c) ← readFin 10 c
      let (i1, c) ← Exact.Certificate.CompactStream.readNat c
      let (i2, c) ← Exact.Certificate.CompactStream.readNat c
      let (i3, c) ← Exact.Certificate.CompactStream.readNat c
      return (.rule (.closedTriangle a b cc i1 i2 i3), c)
  | 11 =>
      let (h, c) ← readFin 16 c
      let (neg, c) ← readBool c
      let (iph, c) ← Exact.Certificate.CompactStream.readNat c
      return (.rule (.phaseEq h neg iph), c)
  | _ => none

@[no_expose] def decodeItems (p : Exact.Certificate.CompactStream.Payload) : Option (List Item) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readItem)

private def itemRow (g : Family) (prior : Array Limit) (other : Limit)
    (sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector) (manual : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row) :
    Item → DiskCovering.N25.Lower.Exact.LinearCertificate.Row
  | .rule r => r.row g prior other sectors
  | .manual idx => manual.getD idx ⟨#[], 0⟩

private def itemCheck (cols : Array Column) (prior : Array Limit) (other : Limit)
    (g : Family) (sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector) (manualLen : Nat) : Item → Bool
  | .rule r => r.check cols prior other g sectors
  | .manual idx => decide (idx < manualLen)

/-- Decode the sparse row list of one spatial rows block. -/
@[no_expose] def itemsData (g : Family) (prior : Array Limit) (other : Limit)
    (sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector) (p : Exact.Certificate.CompactStream.Payload)
    (manual : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row) : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  ((decodeItems p).getD []).map (itemRow g prior other sectors manual)

/-- Check that every item in the payload decodes cleanly and satisfies its soundness predicate. -/
@[no_expose] def checkItems (cols : Array Column) (prior : Array Limit) (other : Limit)
    (g : Family) (sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector) (p : Exact.Certificate.CompactStream.Payload)
    (manualLen : Nat) : Bool :=
  match decodeItems p with
  | none => false
  | some items => items.all (itemCheck cols prior other g sectors manualLen)

private theorem pays_map {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)
    (cols : Array Column) (prior : Array Limit) (other : Limit)
    (sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector) (manual : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row)
    (ready : Ready H prior) (hother : other.contains H)
    (hsec : ∀ i : Fin sectors.size, (sectors[i]).check = true)
    (hmanual : Contraction.Replay.pays (coordinates H cols) manual)
    (items : List Item)
    (hok : items.all (itemCheck cols prior other g sectors manual.length) = true) :
    Contraction.Replay.pays (coordinates H cols) (items.map (itemRow g prior other sectors manual)) := by
  induction items with
  | nil => trivial
  | cons it rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hok
      refine ⟨?_, ih hok.2⟩
      cases it with
      | rule r =>
          exact Rule.sound H cols prior other sectors ready hother hsec r hok.1
      | manual idx =>
          have hlt : idx < manual.length := of_decide_eq_true hok.1
          have hmem : manual[idx] ∈ manual := List.getElem_mem hlt
          have hget : manual.getD idx ⟨#[], 0⟩ = manual[idx] := by
            simp [List.getD, hlt]
          simpa only [itemRow, hget] using Contraction.Replay.pays_mem hmanual hmem

/-- Soundness theorem bridging `checkItems` and optional manual fallback rows to `Replay.pays`. -/
theorem soundWithManual {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)
    (cols : Array Column) (prior : Array Limit) (other : Limit)
    (sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector) (p : Exact.Certificate.CompactStream.Payload)
    (manual : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row)
    (ready : Ready H prior) (hother : other.contains H)
    (hsec : ∀ i : Fin sectors.size, (sectors[i]).check = true)
    (hok : checkItems cols prior other g sectors p manual.length = true)
    (hmanual : Contraction.Replay.pays (coordinates H cols) manual) :
    Contraction.Replay.pays (coordinates H cols) (itemsData g prior other sectors p manual) := by
  unfold checkItems at hok
  unfold itemsData
  cases hd : decodeItems p with
  | none => simp [hd] at hok
  | some items =>
      simp only [hd, Option.getD_some] at hok ⊢
      exact pays_map H cols prior other sectors manual ready hother hsec hmanual items hok

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
