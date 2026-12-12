module

public import DiskCovering.N29.Lower.B16.K10.BoundaryDiscount
meta import DiskCovering.N29.Lower.B16.K10.BoundaryDiscount

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Boundary
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (cross length sqNorm)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes cancel)
open DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast
open K11.Classification.SixteenRingCore.Eleven.Annular.Discount (slope intercept)
open scoped BigOperators

def aux (j : Shell) : Node := ⟨42+j.val,by omega⟩
def bare (i : Node) := i.val < 42 ∨ 52 ≤ i.val
instance (i : Node) : Decidable (bare i) := by unfold bare;infer_instance
def compress (i : Node) : Node := if 52 ≤ i.val then ⟨i.val-10,by omega⟩ else i
def compressLeg (s : Leg) : Leg := {s with a := compress s.a, b := compress s.b}
def baseRow (row : Row) : Row := {row with legs := row.legs.map compressLeg}
def low (t : Atom 96) : Bool := match t with
  | .norm i => decide (i.val < 42)
  | .rod i j | .cross i j => decide (i.val < 42 ∧ j.val < 42)
def pairs : List (ℚ × ℚ) := [(9/10,3/2),(3/4,11/10),(13/20,4/5),
  (3/5,13/20),(11/20,9/20),(13/25,3/10)]
def side (j : Shell) : Atom 96 :=
  if j.val=9 then .rod (shell 0) (shell 9) else .rod (shell j) (shell (j+1))
def tangentForm (j : Shell) (u v : ℚ) : Form := [(-1,.norm (aux j)),(-slope u v,side j)]
def canonicalPoly : Form := [(1/2,.cross (shell 0) (shell 1)),(-1/2,.cross (shell 0) (shell 9)),
  (1/2,.cross (shell 1) (shell 2)),(1/2,.cross (shell 2) (shell 3)),(1/2,.cross (shell 3) (shell 4)),
  (1/2,.cross (shell 4) (shell 5)),(1/2,.cross (shell 5) (shell 6)),(1/2,.cross (shell 6) (shell 7)),
  (1/2,.cross (shell 7) (shell 8)),(1/2,.cross (shell 8) (shell 9))]
def capForm : Form := (List.finRange 10).map (fun j => ((1/2:ℚ),.norm (aux j))) ++ canonicalPoly
def AnnularFee (word : List Nat) (G : Group) : Prop :=
  G.terms.all (fun p => low p.2) = true ∧
  (isRadial G = true ∨ isAffine word G = true ∨ isArea word G = true)
instance (word : List Nat) (G : Group) : Decidable (AnnularFee word G) := by unfold AnnularFee;infer_instance

def CentralFee (G : Group) : Prop := (G.terms=capForm ∧ 14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap ≤ G.cap) ∨
  ∃ j : Shell, ∃ uv∈pairs, 0<uv.1 ∧ 0<uv.2 ∧ G.terms=tangentForm j uv.1 uv.2 ∧ intercept uv.1 uv.2-DiskCovering.N29.Lower.Classification.OriginalArea.faceCap ≤ G.cap
instance (G : Group) : Decidable (CentralFee G) := by unfold CentralFee;infer_instance

def testBoundary (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Bool :=
  match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => true
  | some x => match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => false
    | some row => if row.kind=2 then
      rodsOK (baseRow row) && decide ((∀ s∈row.legs,bare s.a ∧ bare s.b) ∧
        (∀ t∈row.groups.tail, AnnularFee row.word t.1 ∨ CentralFee t.1) ∧
        ∀ (f : Bool) (a : Shell), let g := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a
          chartOK g x f a row.word=true ∧ areaStamp g x f a row.word)
      else true
private def testBoundaryFast (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Bool :=
  match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => true
  | some x => match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => false
    | some row => if row.kind=2 then
        let g := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i
        let all := wholeWord g x false 0
        let sh := pose x false 0
        let b := x.flip
        let o := shift g (sh 0) b
        let rows := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.ownedRows g
        let tris := outerTriangles all ++ innerTriangles all
        let fs := faces row.word
        rodsOK (baseRow row) &&
        decide ((∀ s∈row.legs,bare s.a ∧ bare s.b) ∧
          (∀ t∈row.groups.tail, AnnularFee row.word t.1 ∨ CentralFee t.1) ∧
          (∑ j : Shell, g j) = 16 ∧ (∀ j, g j ≤ 4) ∧
          (∀ j, sh (j+1) = (if b then sh j-1 else sh j+1)) ∧
          indexedApices g sh b o row.word ∧
          all.sum = 16 ∧ all.length = 10 ∧ row.word.sum ≤ 16 ∧ row.word.length ≤ 10 ∧
          (outerTriangles all).take row.word.sum = outerTriangles row.word ∧
          (innerTriangles all).take row.word.length = innerTriangles row.word ∧
          indexedApices g sh b o all ∧ cancel (boundaryChain all) [] = []) &&
        (List.finRange 26).all (fun j => decide (j.val < fs.size → (fs.getD j.val ∅).image (fromSite sh o b) ∈ rows)) &&
        tris.all (fun t => decide ((nodes t).image (fromSite sh o b) ∈ rows))
      else true

private theorem testBoundary_of_fast (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) (h : testBoundaryFast i = true) :
    testBoundary i = true := by
  unfold testBoundary
  unfold testBoundaryFast at h
  cases he : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => rfl
  | some x =>
    rw [he] at h; dsimp only at h ⊢
    cases hs : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => rw [hs] at h; exact h
    | some row =>
      rw [hs] at h; dsimp only at h ⊢
      by_cases hk : row.kind = 2
      · simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        obtain ⟨⟨⟨hrods, hlegs, hfees, hsum, hcap, hstep, hapRow, h1, h2, h3, h4, h5, h6, h7, h8⟩, hst⟩, htris⟩ := h
        have hchart : chartOK (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) x false 0 row.word = true := by
          unfold chartOK; dsimp only; rw [areaCharts_flip_false]
          apply decide_eq_true
          refine ⟨fun j hj => ?_, hstep, hapRow⟩
          have hj' := of_decide_eq_true (List.all_eq_true.mp hst j (List.mem_finRange j)) hj
          exact areaCharts_mem_ownedRows_imp_owns _ _ hj'
        have harea : areaStamp (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) x false 0 row.word := by
          unfold areaStamp; dsimp only; rw [areaCharts_flip_false]
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun t ht => ?_⟩
          exact areaCharts_mem_ownedRows_imp_owns _ _ (of_decide_eq_true (List.all_eq_true.mp htris t ht))
        exact ⟨hrods, hlegs, hfees, fun f a =>
          ⟨areaCharts_chartOK_raw _ hsum hcap x row.word hchart f a,
           areaCharts_areaStamp_raw _ hsum hcap x row.word harea f a⟩⟩
      · simp [hk]

private theorem checked_fast : ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id, testBoundaryFast i = true := by native_decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem checked : ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id, testBoundary i = true :=
  fun i => testBoundary_of_fast i (checked_fast i)

noncomputable section
open scoped Classical
def lift (z : Node → Point) (w : Shell → ℝ) (i : Node) : Point :=
  if h : 42 ≤ i.val ∧ i.val < 52 then (Real.sqrt (w ⟨i.val-42,by omega⟩),0)
  else z (compress i)

private theorem keep {z : Node → Point} {w : Shell → ℝ} {i : Node} (h : i.val<42) :
    lift z w i = z i := by simp [lift,compress,show ¬42≤ i.val by omega,show ¬52≤ i.val by omega]
private theorem outside {z : Node → Point} {w : Shell → ℝ} {i : Node} (h : bare i) :
    lift z w i = z (compress i) := by
  have miss : ¬(42 ≤ i.val ∧ i.val < 52) := by rcases h with h|h <;> omega
  simp [lift,miss]
private theorem sq_aux {z : Node → Point} {w : Shell → ℝ} (pos : ∀ j,0≤w j) (j : Shell) :
    sqNorm (lift z w (aux j)) = w j := by
  simp [aux,lift,show 42+j.val<52 by omega,sqNorm,Real.sq_sqrt (pos j)]
private theorem eval_low {z : Node → Point} {w : Shell → ℝ} {ts : Form} (all : ts.all (fun p => low p.2)=true) :
    eval (lift z w) ts = eval z ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨q,t⟩ := p
    have h := Bool.and_eq_true_iff.mp all
    have e : t.eval (lift z w) = t.eval z := by
      cases t with
      | norm i => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,keep (of_decide_eq_true h.1)]
      | rod i j =>
        obtain ⟨a,b⟩ := of_decide_eq_true h.1
        simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,keep a,keep b]
      | cross i j =>
        obtain ⟨a,b⟩ := of_decide_eq_true h.1
        simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,keep a,keep b]
    simp only [eval,e,ih h.2]

private theorem cycle_value (z : Node → Point) : eval z canonicalPoly = poly (z ∘ shell) := by
  let y := z ∘ shell
  have swap : cross (y 0) (y 9) = -cross (y 9) (y 0) := by simp [cross];ring
  simp only [canonicalPoly,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,poly,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (1/2:ℝ)*cross (y 0) (y 1) + (-1/2*cross (y 0) (y 9) +
    (1/2*cross (y 1) (y 2) + (1/2*cross (y 2) (y 3) + (1/2*cross (y 3) (y 4) +
    (1/2*cross (y 4) (y 5) + (1/2*cross (y 5) (y 6) + (1/2*cross (y 6) (y 7) +
    (1/2*cross (y 7) (y 8) + 1/2*cross (y 8) (y 9))))))))) =
    cross (y 0) (y 1)/2 + (cross (y 1) (y 2)/2 +
    (cross (y 2) (y 3)/2 + (cross (y 3) (y 4)/2 + (cross (y 4) (y 5)/2 +
    (cross (y 5) (y 6)/2 + (cross (y 6) (y 7)/2 + (cross (y 7) (y 8)/2 +
    (cross (y 8) (y 9)/2 + cross (y 9) (y 0)/2))))))))
  rw [swap]
  ring

private theorem central_paid {z : Node → Point} {r : ℝ}
    (H : Bound (z∘shell) r) (G : Group) (good : CentralFee G) :
    eval (lift z H.discount) G.terms ≤ (G.cap:ℝ)*r^2 := by
  let q := lift z H.discount
  have shell_eq (i : Shell) : q (shell i) = z (shell i) := keep (by dsimp [shell];omega)
  rcases good with ⟨h,rate⟩ | ⟨i,⟨u,v⟩,_,hu,hv,h,rate⟩
  · have add (xs : List Shell) : eval q (xs.map (fun j => ((1/2:ℚ),Atom.norm (aux j)))) =
        (xs.map H.discount).sum/2 := by
      induction xs with
      | nil => simp [eval]
      | cons j ts ih =>
        change ((1/2:ℚ):ℝ)*sqNorm (q (aux j)) + _ = (H.discount j+(ts.map H.discount).sum)/2
        rw [sq_aux H.nonnegative,ih];norm_num;ring
    have zq : q ∘ shell=z ∘ shell := funext shell_eq
    rw [h,capForm,value_add,add,←List.ofFn_eq_map,List.sum_ofFn,cycle_value,zq,add_comm]
    have rate' : 14*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ) ≤ (G.cap:ℝ) := by exact_mod_cast rate
    exact H.cap.trans (mul_le_mul_of_nonneg_right rate' (sq_nonneg r))
  · have edge : (side i).eval q = sqDist (z (shell i)) (z (shell (i+1))) := by
      by_cases endpt : i.val=9
      · have eq : i=9 := Fin.ext endpt
        subst i
        change sqDist (q (shell 0)) (q (shell 9)) = sqDist (z (shell 9)) (z (shell 0))
        rw [shell_eq,shell_eq,sqDist_swap]
      · simp only [side,ite_eq_right endpt,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,shell_eq]
    rw [h]
    change ((-1:ℚ):ℝ)*sqNorm (q (aux i)) + (((-slope u v:ℚ):ℝ)*(side i).eval q+0) ≤ _
    rw [sq_aux H.nonnegative,edge,Rat.cast_neg]
    have rate' : (intercept u v:ℝ)-(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ) ≤ (G.cap:ℝ) := by exact_mod_cast rate
    apply le_trans _ (mul_le_mul_of_nonneg_right rate' (sq_nonneg r))
    have bound := H.prices i u v hu hv
    simp only [Function.comp_apply] at bound
    norm_num only [Rat.cast_neg,Rat.cast_one]; linarith only [bound]

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell → Fin n} {hb : (positiveOwners d).card=16}
theorem exclude (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A)
    (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (M : CappedMinimum 29 n r d)
    (L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl) (coarse : 10/49 ≤ r) (cap : r ≤ (Root.cap:ℝ))
    (auto : Autonomous d mark r D.labels Q)
    (none : ∀ t∈D.labels.1, ¬t⊆positiveOwners d) (count : (onBlock D.labels.1 Q).card ≤ 14)
    (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) (f : Bool) (a : Shell) (actual : W.g = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a)
    {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {row : Row} (loc : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i = some x) (read : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x = some row)
    (discounted : row.kind = 2) : False := by
  have bill := checked i
  simp only [testBoundary,loc,read,ite_eq_left discounted,Bool.and_eq_true_iff,decide_eq_true_eq] at bill
  obtain ⟨rods,ends,fees,charts⟩ := bill
  have facts := charts f a
  rw [←actual] at facts
  obtain ⟨valid,stamp⟩ := facts
  obtain ⟨Z⟩ := realize W.drawing (baseRow row) x f a rods valid
  obtain ⟨H⟩ := measured W L Z M identity
  let z := lift Z.z H.discount
  have anchor_eq (j : Hand) : z (anchor j)=Z.z (anchor j) := keep (by exact Nat.lt_trans j.isLt (by decide))
  have anchors : z ∘ anchor=Z.z ∘ anchor := funext anchor_eq
  let measuredRow : Measured row r := by
    refine ⟨z,?_,?_,?_⟩
    · intro s hs
      have paid := Z.rods (compressLeg s) (List.mem_map.mpr ⟨s,hs,rfl⟩)
      change sqDist (lift Z.z H.discount s.a) (lift Z.z H.discount s.b) ≤ _
      rw [outside (ends s hs).1,outside (ends s hs).2]
      exact paid
    · intro j;rw [anchor_eq];exact Z.units j
    · rw [anchors];exact Z.winding
  apply reject_groups read M.covering.1 cap measuredRow
  intro g hg
  change eval z g.1.terms ≤ _
  rcases fees g hg with ⟨lowRange,rad|aff|ar⟩ | central
  · rw [eval_low lowRange];exact radial_paid W Z M cap g.1 rad
  · rw [eval_low lowRange];exact affine_paid W Z A Y auto M coarse cap none g.1 aff
  · rw [eval_low lowRange];exact area_paid W Z A Y M cap auto none count identity stamp g.1 ar
  · exact central_paid H g.1 central

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Boundary
