module

public import DiskCovering.N29.Lower.B18.MixedPhysical
meta import DiskCovering.N29.Lower.B18.MixedPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical

def verifyRemaining (check : Fin 648→Bool) : Bool := decide (∀ t : Fin 648,t≠probe → check t=true)
def remaining : Bool := verifyRemaining verified

private inductive GridTree
  | leaf (dx dy dz : ℚ)
  | guardNode (ok : Bool) (dx dy dz : ℚ) (l r : GridTree)

private def boxOk (b : Bool) (B : Exact.Interval.Bounds) (dx dy dz : ℚ) : Bool :=
  let row := DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
  let A := halfUpper b B.lo
  row.check B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q && Exact.Interval.InverseTrigUpper.asinCheck (argument b B.lo) A && decide (1 < B.lo) &&
    decide ((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - B.lo + shift b) ^ 2 = dx ∧ row.upper = dy ∧ A = dz)

private def mkGridTree (b : Bool) (B : Exact.Interval.Bounds) (k : Nat)
    (active : Array (ℚ × ℚ × ℚ × ℚ)) : GridTree :=
  let row := DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
  let A := halfUpper b B.lo
  let ok := row.check B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q && Exact.Interval.InverseTrigUpper.asinCheck (argument b B.lo) A && decide (1 < B.lo)
  let dx := (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - B.lo + shift b) ^ 2
  let dy := row.upper
  let dz := A
  let rem :=
    if ok then
      active.filter fun (c0, c1, c2, cap) => !(c0 * dx + c1 * dy + c2 * dz ≤ cap)
    else
      active
  if rem.isEmpty then
    .leaf dx dy dz
  else
    match k with
    | 0 => .leaf dx dy dz
    | k' + 1 =>
      .guardNode ok dx dy dz
        (mkGridTree b (Geometry.Circle.HarmonicCapTree.leftHalf B) k' rem)
        (mkGridTree b (Geometry.Circle.HarmonicCapTree.rightHalf B) k' rem)

private def treeValid (b : Bool) (B : Exact.Interval.Bounds) : Nat → GridTree → Bool
  | _, .leaf dx dy dz => boxOk b B dx dy dz
  | 0, .guardNode _ _ _ _ _ _ => false
  | k + 1, .guardNode ok dx dy dz l r =>
      (if ok then boxOk b B dx dy dz else true) &&
      treeValid b (Geometry.Circle.HarmonicCapTree.leftHalf B) k l &&
      treeValid b (Geometry.Circle.HarmonicCapTree.rightHalf B) k r

private def evalGridTree (c0 c1 c2 cap : ℚ) : GridTree → Bool
  | .leaf dx dy dz => decide (c0 * dx + c1 * dy + c2 * dz ≤ cap)
  | .guardNode ok dx dy dz l r =>
      (ok && decide (c0 * dx + c1 * dy + c2 * dz ≤ cap)) ||
      (evalGridTree c0 c1 c2 cap l && evalGridTree c0 c1 c2 cap r)

private theorem boxOk_guard (t : Fin 648) (i : Port t) (B : Exact.Interval.Bounds)
    (dx dy dz : ℚ)
    (hbox : boxOk (double t i) B dx dy dz = true)
    (hineq : decide (last t i * dx + lam t * dy + charge t i * dz ≤ upper t i) = true) :
    Bank.guard t i B = true := by
  unfold boxOk at hbox
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbox hineq
  rcases hbox with ⟨⟨⟨hrow, hasin⟩, h1⟩, hdx, hdy, hdz⟩
  unfold Bank.guard
  dsimp only
  rw [hrow, hasin]
  simp only [Bool.true_and, decide_eq_true_eq]
  refine ⟨h1, ?_⟩
  rw [hdx, hdy, hdz]
  exact hineq

private theorem run_of_guard (t : Fin 648) (i : Port t) (B : Exact.Interval.Bounds)
    (k : Nat) (hg : Bank.guard t i B = true) : run t i B k = true := by
  cases k with
  | zero => rw [run.eq_1]; exact hg
  | succ k' => rw [run.eq_2, hg]; rfl

private theorem tree_sound (t : Fin 648) (i : Port t) (B : Exact.Interval.Bounds)
    (k : Nat) (T : GridTree)
    (hv : treeValid (double t i) B k T = true)
    (he : evalGridTree (last t i) (lam t) (charge t i) (upper t i) T = true) :
    run t i B k = true := by
  induction T generalizing B k with
  | leaf dx dy dz =>
    have hv' : boxOk (double t i) B dx dy dz = true := by
      cases k <;> exact hv
    exact run_of_guard t i B k (boxOk_guard t i B dx dy dz hv' he)
  | guardNode ok dx dy dz l r ihl ihr =>
    cases k with
    | zero => cases hv
    | succ k' =>
      simp only [treeValid, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨hok, hvl⟩, hvr⟩
      simp only [evalGridTree, Bool.or_eq_true, Bool.and_eq_true] at he
      rcases he with ⟨hokT, hineq⟩ | ⟨hel, her⟩
      · subst ok
        exact run_of_guard t i B (k' + 1) (boxOk_guard t i B dx dy dz hok hineq)
      · rw [run.eq_2]
        have hl := ihl (Geometry.Circle.HarmonicCapTree.leftHalf B) k' hvl hel
        have hr := ihr (Geometry.Circle.HarmonicCapTree.rightHalf B) k' hvr her
        rw [hl, hr]
        simp only [Bool.and_self, Bool.or_true]

private def radialWithTrees (treeT treeF : GridTree) (t : Fin 648) : Bool :=
  (List.finRange (m t)).all fun i =>
    evalGridTree (last t i) (lam t) (charge t i) (upper t i) (if double t i then treeT else treeF)

private theorem radialWithTrees_sound (treeT treeF : GridTree)
    (htT : treeValid true { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q } 28 treeT = true)
    (htF : treeValid false { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q } 28 treeF = true)
    (t : Fin 648) (hr : radialWithTrees treeT treeF t = true) :
    radialCheck t = true := by
  unfold radialCheck
  rw [decide_eq_true_iff]
  intro i
  unfold radialWithTrees at hr
  rw [List.all_eq_true] at hr
  have hi := hr i (List.mem_finRange i)
  cases hb : double t i
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hi
    apply tree_sound t i { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q } 28 treeF _ hi
    rw [hb]; exact htF
  · simp only [hb, ↓reduceIte] at hi
    apply tree_sound t i { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q } 28 treeT _ hi
    rw [hb]; exact htT

private def collectQueries (b : Bool) : Array (ℚ × ℚ × ℚ × ℚ) := Id.run do
  let mut qs : Array (ℚ × ℚ × ℚ × ℚ) := #[]
  for idx in [1:648] do
    let t : Fin 648 := ⟨idx % 648, Nat.mod_lt _ (by decide)⟩
    for i in List.finRange (m t) do
      if double t i == b then
        qs := qs.push (last t i, lam t, charge t i, upper t i)
  return qs

private def remainingCheckWithTrees (treeT treeF : GridTree) : Bool :=
  let B0 : Exact.Interval.Bounds := { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q }
  treeValid true B0 28 treeT && treeValid false B0 28 treeF &&
    (List.finRange 648).all fun t =>
      if t == probe then true
      else
        let E := elimination t
        gram t E && radialWithTrees treeT treeF t && angular t (filled t E)

private theorem remainingCheckWithTrees_sound (treeT treeF : GridTree)
    (hc : remainingCheckWithTrees treeT treeF = true) :
    remaining = true := by
  unfold remainingCheckWithTrees at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  rcases hc with ⟨⟨htT, htF⟩, hall⟩
  unfold remaining verifyRemaining
  rw [decide_eq_true_iff]
  intro t htne
  have ht := hall t (List.mem_finRange t)
  have hbeq : (t == probe) = false := beq_false_of_ne htne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
  rcases ht with ⟨⟨hgram, hrad⟩, hang⟩
  unfold verified
  dsimp only
  rw [hgram, radialWithTrees_sound _ _ htT htF t hrad, hang]
  rfl

@[no_expose] def remainingFastCore : Bool :=
  let B0 : Exact.Interval.Bounds := { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q }
  remainingCheckWithTrees
    (mkGridTree true B0 28 (collectQueries true))
    (mkGridTree false B0 28 (collectQueries false))

@[no_expose] def remainingFast : Bool :=
  if remainingFastCore then true else remaining

section
attribute [local irreducible] mkGridTree collectQueries remainingCheckWithTrees remaining
@[csimp] theorem remaining_eq_fast : remaining = remainingFast := by
  unfold remainingFast
  by_cases hc : remainingFastCore = true
  · simp only [hc, ↓reduceIte]
    unfold remainingFastCore at hc
    dsimp only at hc
    exact remainingCheckWithTrees_sound _ _ hc
  · have hfc : remainingFastCore = false := Bool.eq_false_iff.mpr hc
    simp only [hfc, Bool.false_eq_true, ↓reduceIte]
end

theorem remaining_checked : remaining=true := by native_decide

private theorem verifyRemaining_sound (check : Fin 648→Bool) (ok : verifyRemaining check=true)
    (t : Fin 648) (other : t≠probe) : check t=true := by
  unfold verifyRemaining at ok
  exact (of_decide_eq_true ok) t other

theorem normalized : ∀ B : Finset (Fin 9),B.card≤1 → ∀ j∈live B,
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank.relative B j).card≤1 ∧ 0∈live (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank.relative B j) := by native_decide

noncomputable section
private theorem mask_ext {p q : Mask} (h : p.B=q.B) : p=q := by
  cases p; cases q; cases h; rfl

theorem shorter {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a)
    (ears : EarPositions (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (order : DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.Addressed (onBlock D.labels.1 Q) v x y) (counts : FanCounts D Q x y)
    (few : (earStarts (onBlock D.labels.1 Q) v).card≤1)
    (low : 3≤(starOnly (onBlock D.labels.1 Q) x y).card) (high : (starOnly (onBlock D.labels.1 Q) x y).card≤4)
    (rep : ∃ i,o i=o (finRotate 9 i)) : False := by
  let B := earStarts (onBlock D.labels.1 Q) v
  let k : Fin 5 := ⟨(starOnly (onBlock D.labels.1 Q) x y).card,by omega⟩
  obtain ⟨j,hj,originalFaces,_,_,_⟩ := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.placement D P ears order counts
  have normalizedRole := normalized B few j hj
  let o' := o ∘ perm j
  obtain ⟨P',G'⟩ := rotate_labels P G j
  have groups := actual_groups D L W hu P' G'
  have own (i) : o' i∈positiveOwners d := P'.2.2.1 i
  have nonempty : 0<(duplicates o').card := by
    obtain ⟨i,hit⟩ := rep
    obtain ⟨u,rfl⟩ := (perm j).surjective i
    apply Finset.card_pos.mpr
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [o',Function.comp_apply,commutes] using hit⟩⟩
  obtain ⟨t,hB,hk,hR⟩ := addresses (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank.relative B j) normalizedRole.1 normalizedRole.2 k low
    (duplicates o') nonempty groups.2.1 groups.1
  let sourceFaces := faces t
  have actual (u : Fin 11) : Finset.univ.image (fun c => sites v x y j (sourceFaces u c))∈D.labels.1 := by
    simpa only [sourceFaces,faces,hB,hk,DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank.site_shift,DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank.shifted B ears.2.1 j hj k] using originalFaces u
  have circle := DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.original D L W hu hb P' G'
  have sitesEq : (fun i => sites v x y j (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell i))=v ∘ perm j := by
    funext i; simp [sites,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell,i.isLt]
  have real : Network ⟨duplicates o',groups.1⟩ d o' sourceFaces := DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.realize D L hu _ o' _ actual groups.1 (by simpa only [sitesEq] using circle)
  have ident : (⟨duplicates o',groups.1⟩:Mask)=support t := mask_ext hR.symm
  rw [ident] at real
  by_cases first : t=probe
  · subst t
    exact original_probe d o' (fun i => owner_range L hu _ (own i)) real
  · exact impossible t (verifyRemaining_sound verified remaining_checked t first) d o' (fun i => owner_range L hu _ (own i)) real

theorem exclude {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (inc : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (ears : EarPositions (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (dd : y∈neighbors D.labels.1 x) (counts : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (order : DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.Addressed (onBlock D.labels.1 Q) v x y)
    (survive : (earStarts (onBlock D.labels.1 Q) v).card≤1 ∧
      3≤(starOnly (onBlock D.labels.1 Q) x y).card ∧ 3≤(starOnly (onBlock D.labels.1 Q) y x).card)
    (rep : ∃ i,o i=o (finRotate 9 i)) : False := by
  let F := onBlock D.labels.1 Q
  let S := DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
  have tot := counts.2.2.2.2
  change (starOnly F x y).card+(starOnly F y x).card+(F.filter (fun f => f⊆S)).card=9 at tot
  by_cases f : (starOnly F x y).card≤4
  · exact shorter D L W hu hb P G ears order counts survive.1 survive.2.1 f rep
  · have rev : Q \ S={y,x} := pair.trans (Finset.pair_comm x y)
    have count : (F.filter (fun f => y∈f ∧ x∈f)).card=2 := by simpa only [and_comm] using dds
    have swapped := swapped_fan counts
    exact shorter D L W hu hb P G ears (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.original D P inc ears xy.symm rev (neighbor_symm dd) swapped count)
      swapped survive.1 survive.2.2 (by
        change (starOnly F y x).card≤4
        omega) rep
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
