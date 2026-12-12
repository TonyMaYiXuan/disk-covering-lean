module

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge
public import DiskCovering.N29.Lower.B16.K11.CoreCut
public import DiskCovering.N29.Lower.B16.K11.PriceCheck
public import DiskCovering.N29.Lower.B16.K11.EarSurface
public import DiskCovering.N29.Lower.B16.K11.ShiftBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.ShiftBlocks.Group01

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross)
open Geometry.Rod (orient)

open DiskCovering.Energy.Schur.Exact.HermitianSchur DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (polygon)
open scoped BigOperators
open Fin.NatCast

structure Receipt where
  entry : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry
  start : S
  four : Bool
  rod : Nat
  negative : Nat
  other : Nat
  quad : Nat

def read (entries data : Array Int) (j : Nat) : Receipt :=
  let t := fun k => (data.getD (6*j+k) 0).toNat
  ⟨DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.read entries j,⟨t 0 % 11,by omega⟩,decide (t 1=1),t 2,t 3,t 4,t 5⟩

def part (s : Receipt) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.E :=
  if s.four then DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon (fun k : Fin 5 => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV (s.start+(k.val:S)))
  else DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon (fun k : Fin 4 => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV (s.start+(k.val:S)))

def extra (s : Receipt) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.E :=
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale s.rod (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.rod (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV s.start) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV (s.start+(if s.four then 4 else 3)))) ++
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale (-(s.negative:ℚ)) (part s) ++
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale s.other (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV ++ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale (-1) (part s)) ++
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale s.quad (part s)

def budget (s : Receipt) : ℚ :=
  4*s.rod*Root.cap^2+(s.other:ℚ)*(if s.four then 10 else 11)*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap*Root.cap^2+4*s.quad*Root.cap^2

def check (s : Receipt) : Bool :=
  let e := s.entry
  (comparisonFor e.src e.pose e.word && DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice.aligned e) &&
    (decide ((∀ t : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Row,(t.val < 113 ∨ 217 ≤ t.val) → 0 ≤ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.coin e.src t) ∧
      (s.four=true → s.quad=0) ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bill e.src + budget s < 0) &&
      DiskCovering.Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.total e.src ++ extra s))

noncomputable section
variable {n : Nat} {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

theorem polygon_value {n : Nat} [NeZero n] (z : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.V→Point) (f : Fin n→DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.V) :
    eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon f)=polygon (z∘f) := by
  simp only [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_all,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_scale,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.crossTerm,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,polygon,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,one_mul,add_zero,Finset.sum_div,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem excludes (s : Receipt) (ok : check s=true) (Z : Placed W (g s.entry.word) b a)
    (fees : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Charges (g s.entry.word) Z.z r) (areas : AreaWallet (g s.entry.word) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (tiles : Tiles (g s.entry.word))
    (cut : SignedCore.Cut.Bill (Z.z∘inn) s.start s.four r) : False := by
  let e := s.entry
  let z := points e.pose e.word Z.z
  let x := Z.z ∘ inn
  let U : ℝ := Root.cap
  obtain ⟨fst,lst⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨transport,aligned⟩ := Bool.and_eq_true_iff.mp fst
  obtain ⟨cost,schur⟩ := Bool.and_eq_true_iff.mp lst
  obtain ⟨sign,noQuad,cash⟩ := of_decide_eq_true cost
  obtain ⟨forward,images⟩ := of_decide_eq_true aligned
  have sites (j : S) : z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV j)=x j := by simp [z,points,e,forward,images,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,x,Function.comp_def]
  have shell : eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x := by
    rw [polygon_value]
    change (∑ j,cross (z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV j)) (z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV (j+1))))/2=_
    simp_rw [sites];simp only [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly,Finset.sum_div]
  have piece : eval z (part s)=SignedCore.Cut.areaOf x s.start s.four := by
    cases hh : s.four <;> simp [part,hh,polygon_value,SignedCore.Cut.areaOf,SignedCore.Cut.pathArea,
      polygon,sites]
  have old := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.account e.src z sign (fits e.src e.pose e.word transport Z fees areas M cap tiles)
  have psd := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ schur z
  rw [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_append] at psd
  let poly := SignedCore.Cut.areaOf x s.start s.four
  have rr : r^2≤U^2 := pow_le_pow_left₀ M.covering.1 cap 2
  have maxRod := mul_le_mul_of_nonneg_left (cut.rod.trans (mul_le_mul_of_nonneg_left rr (by norm_num)))
    (show 0≤(s.rod:ℝ) by positivity)
  have neg := mul_nonneg (show 0≤(s.negative:ℝ) by positivity) cut.positive
  let count : ℝ := if s.four then 10 else 11
  have countPos : 0≤count := by dsimp [count];split <;> norm_num
  have Apos : 0≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  have inner := mul_le_mul_of_nonneg_left (cut.outside.trans (mul_le_mul_of_nonneg_left rr (mul_nonneg countPos Apos)))
    (show 0≤(s.other:ℝ) by positivity)
  have quad : (s.quad:ℝ)*SignedCore.Cut.areaOf x s.start s.four ≤ (s.quad:ℝ)*(4*U^2) := by
    cases hh : s.four with
    | false =>
      have upper := (cut.upper hh).trans (mul_le_mul_of_nonneg_left rr (by norm_num))
      rw [hh] at upper
      exact mul_le_mul_of_nonneg_left upper (show 0≤(s.quad:ℝ) by positivity)
    | true => simp [noQuad hh]
  have side : eval z (extra s)≤(budget s:ℝ) := by
    simp only [extra,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_append,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_scale,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.rod,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,sites,one_mul,add_zero,
      shell,piece,Rat.cast_natCast,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    have price : (budget s:ℝ)=
        4*(s.rod:ℝ)*U^2+(s.other:ℝ)*count*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*U^2+4*(s.quad:ℝ)*U^2 := by
      cases h : s.four <;> simp [budget,h,U,count]
    rw [price]
    dsimp only [x] at maxRod neg inner quad ⊢
    nlinarith only [maxRod,neg,inner,quad]
  have negBill : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bill e.src:ℝ)+(budget s:ℝ)<0 := by exact_mod_cast cash
  linarith only [old,side,psd,negBill]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (two)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length length_nonneg length_sq length_vsub_triangle vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle Edge nodes rim polygon integral boundary cancel cancel_sum boundary_value triangle_bill)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
open Fin.NatCast

def collar (w : S→Nat) (f : Fin 27) : Triangle 27 :=
  Fin.addCases (m:=11) (n:=16) (motive:=fun _=>Triangle 27) (shellTriangle w) (ownerTriangle w) f
def ear (j : S) : Triangle 27 := (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j-1),DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j+1))

def link {m : Nat} (w : S→Nat) (j : S) (i : Fin m) : Site :=
  if i.val=0 then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j-1) else if i.val+1=m then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j+1)
  else DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt w j.val+i.val-1:Nat):O)

def band (w : S→Nat) (j : S) : Finset (Fin 27) :=
  Finset.univ.filter (fun f => DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j∈nodes (collar w f))

def outerOK (w : S→Nat) : Prop := ∀ f : Fin 27,∃ t : Fin 27,
    nodes (collar w f)=Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get t)
instance (w : S→Nat) : Decidable (outerOK w) := by unfold outerOK;infer_instance

def groupOK (w : S→Nat) (j : S) (m : Nat) [NeZero m] : Prop :=
  (band w j).card+1=m ∧
  (∀ k : Fin m, let tri := ({DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j,link w j k,link w j (k+1)} : Finset Site)
    tri=nodes (ear j) ∨ ∃ f : Fin 27,tri=nodes (collar w f)) ∧
  cancel ((((List.ofFn (fun f : Fin 27 => if f∈band w j then boundary (collar w f) else [])).flatten++
    boundary (ear j))++rim (link (m:=m) w j) true)) [] = []
instance (w : S→Nat) (j : S) (m : Nat) [NeZero m] : Decidable (groupOK w j m) := by unfold groupOK;infer_instance

def Low (w : S→Nat) (j : S) := w j=1 ∨ w j=2
instance (w : S→Nat) (j : S) : Decidable (Low w j) := by unfold Low;infer_instance
def low (w : S→Nat) (T : Finset S) := T.filter (Low w)

def topological (w : S→Nat) (T : Finset S) : Prop :=
  (∀ j∈T,(w j=1 → groupOK w j 4) ∧ (w j=2 → groupOK w j 5)) ∧
  Set.PairwiseDisjoint (↑(low w T) : Set S) (band w)

instance (w : S→Nat) (T : Finset S) : Decidable (topological w T) := by
  unfold topological Set.PairwiseDisjoint Set.Pairwise
  infer_instance

noncomputable section
open scoped Classical
def mass (x : Site→Point) (t : Triangle 27) := Geometry.Rod.orient (x t.1) (x t.2.1) (x t.2.2)/2

private theorem integ (x : Site→Point) (t : Triangle 27) : integral x (boundary t)=mass x t := by
  simp [integral,boundary,B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.edgeValue,mass,Geometry.Rod.orient,cross,vsub]; ring

private theorem flat (x : Site→Point) (ts : List (List (Edge 27))) :
    integral x ts.flatten=(ts.map (integral x)).sum := by
  induction ts with
  | nil => rfl
  | cons e es ih => rw [List.flatten_cons,List.map_cons,List.sum_cons,←ih];simp [integral]

structure Collar (w : S→Nat) (x : Site→Point) (r : ℝ) : Prop where
  disk : ∀ f,∃ c,∀ v∈nodes (collar w f),sqDist (x v) c≤r^2
  face : ∀ f,mass x (collar w f)≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  total : (∑ f,mass x (collar w f)) = polygon (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite)-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite)

variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : S→Nat} {b : Bool} {a : S}

theorem physical (Z : Placed W w b a) (tiles : Tiles w) (ok : outerOK w) : Collar w (Z.z∘center) r := by
  let x:=Z.z∘center
  have disks (f : Fin 27) : ∃ c,∀ j∈nodes (collar w f),sqDist (x j) c≤r^2 := by
    obtain ⟨t,eq⟩ := ok f
    exact ⟨Z.z (face t),fun j hj => Z.faceCost t j (eq ▸ hj)⟩
  have price (f : Fin 27) : mass x (collar w f) ≤ (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
    have H := triangle_bill x [collar w f] (by intro t ht; obtain rfl := List.mem_singleton.mp ht;exact disks f)
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,integ,List.length_singleton,Nat.cast_one,one_mul] using H
  have cash := cancel_sum x (((List.ofFn (shellTriangle w)).flatMap boundary++
    (List.ofFn (ownerTriangle w)).flatMap boundary)++rim DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite false++rim (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=11)) true) []
  rw [tiles.2] at cash
  have add (l k : List (Edge 27)) : integral x (l++k)=integral x l+integral x k := by simp [integral]
  have ts {n : Nat} (rows : Fin n→Triangle 27) : integral x ((List.ofFn rows).flatMap boundary) =
      ∑ i,mass x (rows i) := by
    have expand (l : List (Triangle 27)) : integral x (l.flatMap boundary)=(l.map (mass x)).sum := by
      induction l with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.flatMap_cons,add,integ,List.map_cons,List.sum_cons,ih]
    rw [expand,List.map_ofFn,List.sum_ofFn]
    rfl
  simp only [add,ts,boundary_value,Bool.false_eq_true,ite_false,ite_true,show integral x []=0 from rfl,add_zero] at cash
  refine ⟨disks,price,?_⟩
  rw [Fin.sum_univ_add (a:=11) (b:=16)]
  simp only [collar,Fin.addCases_left,Fin.addCases_right]
  have ring : polygon (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite) := by simp [polygon,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly,Finset.sum_div]
  change _=polygon (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite)-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite)
  linarith only [cash,ring]

def localCap (d : Nat) : ℚ := if d=1 then 4 else if d=2 then 249/40 else 0
def tax (d : Nat) : ℚ := if d=1 then 119/100 else if d=2 then 27/100 else 0

def perim (x : Site→Point) (w : S→Nat) (j : S) : ℝ :=
  if w j=1 then polygon (x∘link (m:=4) w j) else if w j=2 then polygon (x∘link (m:=5) w j) else 0

private theorem local_group {m : Nat} [NeZero m] {w : S→Nat} {j : S} (ok : groupOK w j m)
    {x : Site→Point} (C : Collar w x r) (ed : ∃ p,∀ k∈nodes (ear j),sqDist (x k) p≤r^2) :
    (∀ i : Fin m,∃ t,sqDist t (x (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j))≤r^2 ∧ sqDist t (x (link w j i))≤r^2 ∧
        sqDist t (x (link w j (i+1)))≤r^2) ∧
      (∑ f∈band w j,mass x (collar w f))+mass x (ear j)=polygon (x∘link (m:=m) w j) := by
  constructor
  · intro i
    let f : Finset Site := {DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j,link w j i,link w j (i+1)}
    have disk : ∃ t,∀ l∈f,sqDist (x l) t≤r^2 := by
      rcases ok.2.1 i with h|⟨k,h⟩
      · simpa only [f,h] using ed
      · simpa only [f,h] using C.disk k
    obtain ⟨t,cost⟩ := disk
    exact ⟨t,(sqDist_swap _ _).trans_le (cost _ (by simp [f])),(sqDist_swap _ _).trans_le (cost _ (by simp [f])),
      (sqDist_swap _ _).trans_le (cost _ (by simp [f]))⟩
  · let H := fun f : Fin 27 => if f∈band w j then boundary (collar w f) else []
    have pay := cancel_sum x (((List.ofFn H).flatten++boundary (ear j))++rim (link (m:=m) w j) true) []
    rw [ok.2.2] at pay
    have add (l k : List (Edge 27)) : integral x (l++k)=integral x l+integral x k := by simp [integral]
    have term (f : Fin 27) : integral x (H f)=if f∈band w j then mass x (collar w f) else 0 := by
      by_cases hf : f∈band w j
      · simp only [H,ite_eq_left hf,integ]
      · simp [H,hf,integral]
    simp only [add,flat,List.map_ofFn,List.sum_ofFn,Function.comp_apply,term,←Finset.sum_filter,integ,
      show integral x []=0 from rfl,add_zero,boundary_value,ite_true] at pay
    have support : Finset.univ.filter (fun f => f∈band w j)=band w j := by ext; simp
    rw [support] at pay
    linarith only [pay]

theorem local_bill {w : S→Nat} {x : Site→Point} (C : Collar w x r) (j : S)
    (ok : (w j=1 → groupOK w j 4) ∧ (w j=2 → groupOK w j 5))
    (ed : ∃ p,∀ k∈nodes (ear j),sqDist (x k) p≤r^2) :
    perim x w j ≤ (localCap (w j):ℝ)*r^2 ∧
    (Low w j → (∑ f∈band w j,mass x (collar w f))+mass x (ear j)=perim x w j) := by
  by_cases one : w j=1
  · obtain ⟨disk,chain⟩ := local_group (ok.1 one) C ed
    let curve := x∘link (m:=4) w j
    have edge (i : Fin 4) : sqDist (curve i) (curve (i+1))≤4*r^2 := by
      obtain ⟨c,_,a,b⟩ := disk i
      have v := length_vsub_triangle (curve i) c (curve (i+1))
      have len0 := length_le_radius_of_sqDist_le (abs_nonneg r) (by simpa [sq_abs] using (sqDist_swap _ _).trans_le a)
      have len1 := length_le_radius_of_sqDist_le (abs_nonneg r) (by simpa [sq_abs] using b)
      change length (vsub (curve i) c) ≤ |r| at len0
      change length (vsub c (curve (i+1))) ≤ |r| at len1
      have sum : length (vsub (curve i) (curve (i+1))) ≤ 2*|r| := by linarith only [v,len0,len1]
      have sq := pow_le_pow_left₀ (length_nonneg _) sum 2
      rw [length_sq] at sq
      change sqDist (curve i) (curve (i+1))≤(2*|r|)^2 at sq
      nlinarith only [sq,sq_abs r]
    have sides := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun i _ => edge i)
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at sides
    exact ⟨by simpa [perim,localCap,one] using (show polygon curve≤4*r^2 by linarith only [SignedCore.Cut.quadrilateral curve,sides]),
      fun _ => by simpa [perim,one] using chain⟩
  by_cases two : w j=2
  · obtain ⟨disk,chain⟩ := local_group (ok.2 two) C ed
    exact ⟨by simpa [perim,localCap,one,two] using pentagon (x∘link (m:=5) w j) (x (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j)) r disk,
      fun _ => by simpa [perim,one,two] using chain⟩
  · simp [perim,localCap,one,two,Low]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted

def entry (i : Id) : Option Recipe :=
  if i.val < 518 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block000.values (i.val - 0) else
  if i.val < 902 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block001.values (i.val - 518) else
  if i.val < 1310 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block002.values (i.val - 902) else
  if i.val < 1590 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block003.values (i.val - 1310) else
  if i.val < 1747 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block004.values (i.val - 1590) else
  if i.val < 1905 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block005.values (i.val - 1747) else
  if i.val < 2239 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block006.values (i.val - 1905) else
  if i.val < 2749 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block007.values (i.val - 2239) else
  if i.val < 3184 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block008.values (i.val - 2749) else
  if i.val < 3435 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block009.values (i.val - 3184) else
  if i.val < 3826 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block010.values (i.val - 3435) else
  if i.val < 4021 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block011.values (i.val - 3826) else
  if i.val < 4193 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block012.values (i.val - 4021) else
  if i.val < 4346 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block013.values (i.val - 4193) else
  if i.val < 4511 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block014.values (i.val - 4346) else
  if i.val < 4684 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block015.values (i.val - 4511) else
  if i.val < 4784 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block016.values (i.val - 4684) else
  if i.val < 4918 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block017.values (i.val - 4784) else
  if i.val < 5372 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block018.values (i.val - 4918) else
  if i.val < 5645 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block019.values (i.val - 5372) else
  if i.val < 5851 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block020.values (i.val - 5645) else
  if i.val < 6064 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block021.values (i.val - 5851) else
  if i.val < 6208 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block022.values (i.val - 6064) else
  if i.val < 6313 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block023.values (i.val - 6208) else
  if i.val < 6428 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block024.values (i.val - 6313) else
  if i.val < 6619 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block025.values (i.val - 6428) else
  if i.val < 6776 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block026.values (i.val - 6619) else
  if i.val < 6898 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block027.values (i.val - 6776) else
  if i.val < 7032 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block028.values (i.val - 6898) else
  if i.val < 7160 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block029.values (i.val - 7032) else
  if i.val < 7277 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block030.values (i.val - 7160) else
  if i.val < 7376 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block031.values (i.val - 7277) else
  if i.val < 7491 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block032.values (i.val - 7376) else
  if i.val < 7658 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block033.values (i.val - 7491) else
  if i.val < 7795 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block034.values (i.val - 7658) else
  if i.val < 7942 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block035.values (i.val - 7795) else
  if i.val < 8224 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block036.values (i.val - 7942) else
  if i.val < 8383 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block037.values (i.val - 8224) else
  if i.val < 8498 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block038.values (i.val - 8383) else
  if i.val < 8673 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block039.values (i.val - 8498) else
  if i.val < 8816 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block040.values (i.val - 8673) else
  if i.val < 9020 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block041.values (i.val - 8816) else
  if i.val < 9169 then lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block042.values (i.val - 9020) else
  lookup ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block043.values (i.val - 9169)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem entry_good (i : Id) (x : Recipe) (eq : entry i = some x) : Good x i ∧ comparison x i = true := by
  have bound : i.val < 9312 := i.isLt
  unfold entry at eq
  by_cases hit : i.val < 518
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block000.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 902
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block001.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 1310
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block002.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 1590
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block003.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 1747
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block004.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 1905
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block005.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 2239
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block006.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 2749
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block007.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 3184
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block008.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 3435
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block009.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 3826
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block010.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 4021
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block011.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 4193
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block012.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 4346
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block013.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 4511
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block014.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 4684
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block015.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 4784
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block016.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 4918
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block017.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 5372
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block018.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 5645
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block019.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 5851
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block020.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 6064
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block021.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 6208
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block022.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 6313
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block023.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 6428
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block024.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 6619
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block025.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 6776
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block026.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 6898
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block027.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 7032
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block028.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 7160
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block029.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 7277
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block030.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 7376
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block031.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 7491
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block032.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 7658
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block033.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 7795
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block034.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 7942
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block035.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 8224
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block036.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 8383
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block037.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 8498
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block038.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 8673
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block039.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 8816
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block040.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 9020
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block041.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  by_cases hit : i.val < 9169
  · rw [ite_eq_left hit] at eq
    exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block042.checked.2.2 i (by omega) (by omega) x eq
  rw [ite_eq_right hit] at eq
  exact range_at ShiftBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Block043.checked.2.2 i (by omega) (by omega) x eq

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (two)

open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (polygon)
open scoped BigOperators Classical
noncomputable section

theorem whole {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} {r : ℝ} {x : Site→Point} {w : S→Nat} (T : Finset S)
    (C : SignedCore.Cut.Chart (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite) s r) (H : Collar w x r) (trueEar : ∀ j∈T,present s (addr C j))
    (top : topological w T) :
    polygon (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite) ≤ (40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-(∑ j∈T,(tax (w j):ℝ)))*r^2 := by
  let L := low w T
  let F := L.biUnion (band w)
  let A : ℝ := DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  let pay := fun i => mass x (collar w i)
  have seen (j : S) (hj : j∈L) := trueEar j (Finset.mem_filter.mp hj).1
  have physical (j : S) (hj : j∈L) : ∃ p,∀ k∈B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.nodes (ear j),sqDist (x k) p≤r^2 := by
    obtain ⟨p,prev,tip,next⟩ := (actual C (seen j hj)).2
    refine ⟨p,?_⟩
    intro k hk
    simp only [ear,B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.nodes,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact prev
    · exact tip
    · exact next
  have round (j : S) (hj : j∈L) :
      (∑ f∈band w j,pay f)+signed (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite) j+(tax (w j):ℝ)*r^2 ≤
        (((band w j).card:ℝ)+1)*A*r^2 := by
    obtain ⟨inT,small⟩ := Finset.mem_filter.mp hj
    have side := top.1 j inT
    obtain ⟨bill,chain⟩ := local_bill H j side (physical j hj)
    have eq : (∑ f∈band w j,pay f)+signed (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite) j=perim x w j := chain small
    rw [eq]
    rcases small with one|two
    · have count := (side.1 one).1
      have qty : ((band w j).card:ℝ)+1=4 := by exact_mod_cast count
      rw [qty,one]
      rw [one] at bill
      norm_num [localCap,tax,A,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] at bill ⊢
      nlinarith only [bill,sq_nonneg r]
    · have count := (side.2 two).1
      have qty : ((band w j).card:ℝ)+1=5 := by exact_mod_cast count
      rw [qty,two]
      rw [two] at bill
      norm_num [localCap,tax,A,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] at bill ⊢
      nlinarith only [bill,sq_nonneg r]
  have agg := Finset.sum_le_sum (s:=L) (fun j hj => round j hj)
  have outside := exterior C L seen
  have distant := Finset.sum_le_sum (s:=Finset.univ \ F) (fun f _ => H.face f)
  change (∑ i∈Finset.univ \ F,pay i) ≤ _ at distant
  simp only [Finset.sum_const,nsmul_eq_mul] at distant
  have collected : (∑ i∈F,pay i) = ∑ j∈L,∑ f∈band w j,pay f := Finset.sum_biUnion top.2
  have countF : (F.card:ℝ)=∑ j∈L,((band w j).card:ℝ) := by exact_mod_cast (Finset.card_biUnion top.2)
  have total := Finset.sum_sdiff (f:=pay) (show F⊆Finset.univ from Finset.subset_univ _)
  have amount : (((Finset.univ : Finset (Fin 27)) \ F).card:ℝ)+(F.card:ℝ)=27 := by
    exact_mod_cast (show ((Finset.univ : Finset (Fin 27)) \ F).card+F.card=27 from
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)).trans (by simp))
  have taxAll : (∑ j∈L,(tax (w j):ℝ))=∑ j∈T,(tax (w j):ℝ) := by
    change (∑ j∈T.filter (Low w),(tax (w j):ℝ))=_
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : Low w j
    · simp [h]
    · have lo : w j≠1 ∧ w j≠2 := by simpa [Low] using h
      simp [h,tax,lo]
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,mul_one,←collected,←countF,taxAll] at agg
  rw [show (((Finset.univ : Finset (Fin 27)) \ F).card:ℝ)=27-F.card by linarith only [amount]] at distant
  have shell := H.total
  change (∑ i,pay i)=polygon (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite)-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite) at shell
  change _ ≤ (40*A-_)*r^2
  change _ ≤ (13-(L.card:ℝ))*A*r^2 at outside
  change _ ≤ (27-(F.card:ℝ))*(A*r^2) at distant
  linarith only [agg,outside,distant,total,shell]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross vsub)
open DiskCovering.Energy.Schur.Exact.HermitianSchur DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient)
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes polygon)
open scoped BigOperators
open Fin.NatCast

structure Ticket where
  tip : S
  p : Nat
  q : Nat
  r : Nat
  link : Nat
  deriving Inhabited
structure Receipt where
  entry : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry
  tickets : List Ticket
  outer : Nat
  inner : Nat
  strong : Bool

def read (entry data : Array Int) (j off : Nat) : Receipt :=
  let v := fun i => (data.getD (off+i) 0).toNat
  let tickets := (List.range (v 0)).map (fun k => let l := 4+5*k
    Ticket.mk ⟨v l%11,by omega⟩ (v (l+1)) (v (l+2)) (v (l+3)) (v (l+4)))
  ⟨DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.read entry j,tickets,v 1,v 2,decide (v 3=1)⟩

def used (s : Receipt) : Finset S := (s.tickets.map Ticket.tip).toFinset
def atTip (s : Receipt) (j : S) := (s.tickets.find? (fun t => t.tip==j)).getD default
def total (t : Ticket) : ℚ := (t.p:ℚ)+t.q+t.r
def site (v : Site) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.V :=
  if h : v.val<11 then DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV ⟨v.val,h⟩ else DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.ownV ⟨v.val-11,by omega⟩
def localForm (w : S→Nat) (j : S) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.E :=
  if w j=1 then DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon (site∘DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.link (m:=4) w j)
  else if w j=2 then DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon (site∘DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.link (m:=5) w j) else []
def body (s : Receipt) (j : S) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.E :=
  let t:=atTip s j
  let a:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV (j-1); let b:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV j; let c:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV (j+1)
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale ((t.p:ℚ)*t.q/total t) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.rod a b) ++
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale ((t.p:ℚ)*t.r/total t) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.rod a c) ++
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale ((t.q:ℚ)*t.r/total t) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.rod b c) ++
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale (-(s.inner:ℚ)) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.triangle (a,b,c)) ++ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale t.link (localForm (g s.entry.word) j)

def extra (s : Receipt) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.E :=
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale s.outer (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.ownV) ++ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale s.inner (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV) ++
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.all (fun j : S => if j∈used s then body s j else [])

def charged (s : Receipt) : ℚ :=
  let w := g s.entry.word
  let loss := if s.strong then ∑ j∈used s,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.tax (w j) else 27/100
  s.outer*(40*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-loss)+(s.inner:ℚ)*(13-((used s).card:ℚ))*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap+
    ∑ j∈used s,(total (atTip s j)+(atTip s j).link*DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.localCap (w j))

def aligned (e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry) : Bool :=
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice.aligned e && decide (∀ i : Site,(frame e.pose e.word).image.get (site i)=center i)

def valid (s : Receipt) : Bool :=
  let e:=s.entry
  (comparisonFor e.src e.pose e.word && aligned e) &&
    decide ((∀ t : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Row,(t.val < 113 ∨ 217 ≤ t.val) → 0 ≤ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.coin e.src t) ∧
      (∀ j∈used s,0<total (atTip s j)) ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.outerOK (g e.word) ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.topological (g e.word) (used s) ∧
        0≤charged s)

def cost (s : Receipt) : ℚ := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bill s.entry.src+charged s*Root.cap^2
def form (s : Receipt) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.E := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.total s.entry.src++extra s
def check (s : Receipt) : Bool := valid s && (decide (cost s<0) && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (form s))

noncomputable section
open scoped Classical
theorem transfer (a b c w : Point) (p q u R : ℝ) (hp : 0≤p) (hq : 0≤q) (hu : 0≤u)
    (pos : 0<p+q+u) (ra : sqDist a w≤R) (rb : sqDist b w≤R) (rc : sqDist c w≤R) :
    p*q/(p+q+u)*sqDist a b + p*u/(p+q+u)*sqDist a c + q*u/(p+q+u)*sqDist b c ≤ (p+q+u)*R := by
  let A:=p*(a.1-w.1)+q*(b.1-w.1)+u*(c.1-w.1)
  let B:=p*(a.2-w.2)+q*(b.2-w.2)+u*(c.2-w.2)
  have id : (p+q+u)*(p*sqDist a w+q*sqDist b w+u*sqDist c w)-
      (p*q*sqDist a b+p*u*sqDist a c+q*u*sqDist b c)=A^2+B^2 := by dsimp [A,B,sqDist];ring
  have paid := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ra hp)
    (mul_le_mul_of_nonneg_left rb hq)) (mul_le_mul_of_nonneg_left rc hu)) pos.le
  field_simp [pos.ne']; nlinarith only [id,paid,sq_nonneg A,sq_nonneg B]

variable {n : Nat} {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

set_option maxHeartbeats 650000 in
theorem estimate (s : Receipt) (pass : valid s=true) (Z : Placed W (g s.entry.word) b a)
    (fees : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Charges (g s.entry.word) Z.z r) (areas : AreaWallet (g s.entry.word) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (tiles : Tiles (g s.entry.word))
    {shape : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} (C : SignedCore.Cut.Chart (Z.z∘inn) shape r)
    (seen : ∀ j∈used s,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.present shape (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.addr C j)) :
    eval (points s.entry.pose s.entry.word Z.z) (form s) ≤ (cost s:ℝ) := by
  let e:=s.entry
  let w:=g e.word
  let z:=points e.pose e.word Z.z
  let x:=Z.z∘center
  let y:=Z.z∘inn
  let A:ℝ:=DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  let U:ℝ:=Root.cap
  obtain ⟨fst,feesOK⟩:=Bool.and_eq_true_iff.mp pass
  obtain ⟨route,frameOK⟩:=Bool.and_eq_true_iff.mp fst
  obtain ⟨sign,positive,outerOK,top,nonneg⟩:=of_decide_eq_true feesOK
  obtain ⟨shellOK,nodesOK⟩:=Bool.and_eq_true_iff.mp frameOK
  obtain ⟨turn,images⟩:=of_decide_eq_true shellOK
  have image:=of_decide_eq_true nodesOK
  have sites (k : Site) : z (site k)=x k := by simp [z,points,e,turn,image,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,x,Function.comp_def]
  have inside (j : S) : z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV j)=y j := by simp [z,points,e,turn,images,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,y,Function.comp_def]
  have outside (j : O) : z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.ownV j)=Z.z (own j) := by
    have eq : site (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=11) j)=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.ownV j := by simp [site,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite]
    rw [←eq,sites];rfl
  have collar:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.physical Z tiles outerOK
  have shellEq : eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly y := by
    rw [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.polygon_value];simp [polygon,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly,Finset.sum_div,inside]
  have ownerEq : eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.ownV)=ownerArea Z.z := by
    rw [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.polygon_value];simp [polygon,ownerArea,Finset.sum_div,outside]
  have innerArea := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.exterior C (used s) seen
  let loss : ℝ := if s.strong then ∑ j∈used s,(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.tax (w j):ℝ) else 27/100
  have ownCost : ownerArea Z.z≤(40*A-loss)*r^2 := by
    cases strong : s.strong with
    | false => simpa [loss,strong,A] using areas.whole
    | true =>
      have H := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.whole (x:=x) (w:=w) (used s) C collar seen top
      simpa [loss,strong,A,polygon,ownerArea,Finset.sum_div,x,own,Function.comp_def] using H
  have localBound (j : S) (hj : j∈used s) : eval z (body s j) ≤
      ((total (atTip s j):ℝ)+((atTip s j).link:ℝ)*(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.localCap (w j):ℝ))*r^2-(s.inner:ℝ)*DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.signed y j := by
    let t:=atTip s j
    obtain ⟨_,wt,ra,rb,rc⟩:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.actual C (seen j hj)
    have tt : 0<(t.p:ℝ)+t.q+t.r := by
      have h : 0<(total t:ℝ) := (Rat.cast_pos (K:=ℝ)).2 (positive j hj)
      simpa only [total,Rat.cast_add,Rat.cast_natCast] using h
    have tr:=transfer (y (j-1)) (y j) (y (j+1)) wt t.p t.q t.r (r^2)
      (by positivity) (by positivity) (by positivity) tt ra rb rc
    have disk : ∃ p,∀ k∈nodes (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.ear j),sqDist (x k) p≤r^2 := by
      refine ⟨wt,?_⟩
      intro k hk
      simp only [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.ear,nodes,Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl
      · exact ra
      · exact rb
      · exact rc
    have star:=(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.local_bill collar j (top.1 j hj) disk).1
    have sector : eval z (localForm w j) = DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.perim x w j := by
      unfold localForm DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.perim
      split_ifs <;> simp [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.polygon_value,polygon,sites,Function.comp_def,eval]
    have tri : eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.triangle (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV (j-1),DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV j,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV (j+1)))=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.signed y j := by
      simp [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.triangle,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_scale,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.crossTerm,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,inside,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.signed,
        Geometry.Rod.orient,cross,vsub]; ring
    change eval z (localForm (g s.entry.word) j) = DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.perim x w j at sector
    change DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.perim x w j ≤ (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.localCap (w j):ℝ)*r^2 at star
    have paid := mul_le_mul_of_nonneg_left star (show 0≤(t.link:ℝ) by positivity)
    simp only [body,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_append,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_scale,tri,sector,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.rod,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,inside,Rat.cast_div,
      Rat.cast_neg,Rat.cast_mul,Rat.cast_natCast,Rat.cast_one,one_mul,add_zero,total,Rat.cast_add]
    change _ ≤ ((t.p:ℝ)+t.q+t.r+(t.link:ℝ)*(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.localCap (w j):ℝ))*r^2-_
    nlinarith only [tr,paid]
  have aggregate:=Finset.sum_le_sum (s:=used s) (fun j hj=>localBound j hj)
  simp only [Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum] at aggregate
  change DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly y-(∑ j∈used s,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.signed y j) ≤ (13-(used s).card)*A*r^2 at innerArea
  have delta:=mul_le_mul_of_nonneg_left innerArea (show 0≤(s.inner:ℝ) by positivity)
  have outer:=mul_le_mul_of_nonneg_left ownCost (show 0≤(s.outer:ℝ) by positivity)
  have sumFee : eval z (extra s)≤(charged s:ℝ)*r^2 := by
    simp only [extra,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_append,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_scale,shellEq,ownerEq,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_all,Rat.cast_natCast]
    have terms : (∑ j : S,eval z (if j∈used s then body s j else []))=∑ j∈used s,eval z (body s j) := by
      simp [apply_ite,eval]
    rw [terms]
    unfold charged
    push_cast
    have lossEq : ((if s.strong then ∑ j∈used s,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.tax (g s.entry.word j) else 27/100 : ℚ):ℝ)=loss := by
      cases bit : s.strong <;> simp [bit,loss,w,e,Rat.cast_sum]
    rw [lossEq]
    change _ ≤ ((s.outer:ℝ)*(40*A-loss)+(s.inner:ℝ)*(13-(used s).card)*A+_)*r^2
    nlinarith only [outer,delta,aggregate]
  have previous:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.account e.src z sign (fits e.src e.pose e.word route Z fees areas M cap tiles)
  have lim:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.covering.1 cap 2) (by exact_mod_cast nonneg : 0≤(charged s:ℝ))
  rw [form,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_append,cost]
  push_cast
  exact add_le_add previous (sumFee.trans lim)

theorem excludes (s : Receipt) (pass : check s=true) (Z : Placed W (g s.entry.word) b a)
    (fees : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Charges (g s.entry.word) Z.z r) (areas : AreaWallet (g s.entry.word) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (tiles : Tiles (g s.entry.word))
    {shape : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} (C : SignedCore.Cut.Chart (Z.z∘inn) shape r)
    (seen : ∀ j∈used s,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.present shape (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.addr C j)) : False := by
  obtain ⟨read,pass⟩:=Bool.and_eq_true_iff.mp pass
  obtain ⟨cash,schur⟩:=Bool.and_eq_true_iff.mp pass
  have paid:=estimate s read Z fees areas M cap tiles C seen
  have pos:=DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ schur (points s.entry.pose s.entry.word Z.z)
  have neg : (cost s:ℝ)<0 := by exact_mod_cast (of_decide_eq_true cash)
  linarith only [paid,pos,neg]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears
