module

public import DiskCovering.N29.Lower.B17.K10.Twin.Placed
meta import DiskCovering.N29.Lower.B17.K10.Twin.Placed

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent Inner far inner)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (outer)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (choose global holds)
open Geometry.Basic (length vsmul)
open Geometry.Radial (sqDist_swap sqDist_vsmul)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Geometry.Basic.OrthogonalPhase
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators Classical

def safe (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) :=
  decide (s.faces.length≤22 ∧ ∀ f∈s.faces,f.length=3 ∧ ∀ i∈f,22≤ i.val)
theorem rows_safe : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank.all safe=true:=by native_decide

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

structure Contacts (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (x y : Fin n)
    (b : Bool) (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) extends Chart C t x y b s where
  centers : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex→Point
  site : ∀ i,22≤ i.val → centers i=coord b d (point C t s i)
  near : centers DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.X=coord b d x
  far : centers DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Y=coord b d y
  at_face : ∀ j (hj : j<s.faces.length),∀ i∈s.faces[j],
    sqDist (centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.witness j)) (centers i)≤1 ∧
    ∀ k,22≤k.val → sqDist (centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.witness j)) (centers i)≤sqDist (centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.witness j)) (centers k)

theorem contacts (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (t : Ticket) (mem : t∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.bank) {x y} (drawn : Drawn C t x y)
    {b : Bool} {s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row} (chart : Chart C t x y b s) : Nonempty (Contacts C t x y b s):=by
  have safe:=of_decide_eq_true (List.all_eq_true.mp rows_safe s chart.active)
  have live (j : Fin s.faces.length) : ∃ w,inUnitDisk w ∧
      ∀ i∈s.faces[j.val],sqDist (d (point C t s i)) w≤r^2 ∧
        ∀ k : Fin n,sqDist w (d (point C t s i))≤sqDist w (d k):=by
    let f:=s.faces[j.val]
    have real:=real_faces C t mem drawn chart f (List.getElem_mem j.isLt)
    obtain ⟨w,u,legs⟩:=D.face_rods cover real
    refine ⟨w,u,fun i h=>legs _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr h))⟩
  choose w _ paid using live
  let Z (i : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex):Point:=if h:i.val<s.faces.length then reflected b (vsmul (q:ℝ) (w ⟨i.val,h⟩)) else coord b d (point C t s i)
  have outer (i : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex) (hi : 22≤ i.val) : Z i=coord b d (point C t s i):=by
    dsimp only [Z]
    rw [dite_eq_right (show ¬i.val < s.faces.length by omega)]
  have global : (q:ℝ)^2*r^2≤1:=by
    have lim:=pow_le_pow_left₀ M.covering.1 cap 2
    exact (mul_le_mul_of_nonneg_left lim (sq_nonneg _)).trans (by norm_num [q,Root.cap])
  refine ⟨⟨chart,Z,outer,?_,?_,?_⟩⟩
  · rw [outer _ (by decide)];exact congrArg (coord b d) drawn.near
  · rw [outer _ (by decide)];exact congrArg (coord b d) drawn.far
  · intro j hj i hi
    let J : Fin s.faces.length:=⟨j,hj⟩
    have h22:= (safe.2 _ (List.getElem_mem hj)).2 i hi
    have val : (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.witness j).val=j:=by change j%44=j;exact Nat.mod_eq_of_lt (by omega)
    have hit : Z (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.witness j)=reflected b (vsmul (q:ℝ) (w J)):=by simp [Z,val,hj,J]
    obtain ⟨leg,empty⟩:=paid J i hi
    rw [hit,outer _ h22]
    constructor
    · change sqDist (reflected b _) (reflected b (vsmul (q:ℝ) _))≤1
      rw [reflected_distance,sqDist_vsmul,sqDist_swap]
      exact (mul_le_mul_of_nonneg_left leg (sq_nonneg _)).trans global
    · intro k hk
      rw [outer _ hk]
      change sqDist (reflected b _) (reflected b (vsmul (q:ℝ) _))≤sqDist (reflected b _) (reflected b (vsmul (q:ℝ) _))
      rw [reflected_distance,reflected_distance,sqDist_vsmul,sqDist_vsmul]
      exact mul_le_mul_of_nonneg_left (empty _) (sq_nonneg _)

theorem receipts {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover} {t : Ticket} {x y : Fin n} {b : Bool} {s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row}
    (W : Contacts C t x y b s) :
    (∀ j (hj : j<s.faces.length),eval W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.rods j s.faces[j])≤3) ∧
    (∀ j (hj : j<s.faces.length) i, i∈s.faces[j] → ∀ k,22≤k.val →
      (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.difference j i k).holds W.centers) ∧
    ∀ j (hj : j<s.faces.length) i k, i∈s.faces[j] → k∈s.faces[j] → (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.difference j i k true).holds W.centers:=by
  have safe:=of_decide_eq_true (List.all_eq_true.mp rows_safe s W.active)
  constructor
  · intro j hj
    let f:=s.faces[j]
    have size:= (safe.2 f (List.getElem_mem hj)).1
    have lifts (xs : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Face) (hit : ∀ i∈xs,i∈f) : eval W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.rods j xs)≤(xs.length:ℝ):=by
      induction xs with
      | nil=>simp [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.rods,eval]
      | cons i xs ih=>
        have fee:=(W.at_face j hj i (hit i List.mem_cons_self)).1
        have rest:=ih (fun k h=>hit k (List.mem_cons_of_mem _ h))
        change eval W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.rods j (i::xs))≤_
        simp only [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.rods,List.map_cons,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_one,one_mul,List.length_cons,Nat.cast_add,Nat.cast_one] at rest ⊢
        linarith only [fee,rest]
    exact (lifts f (fun _ h=>h)).trans (by rw [size];norm_num)
  constructor
  · intro j hj i hi k hk
    have h:=(W.at_face j hj i hi).2 k hk
    simpa [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.difference,Form.Rule.holds,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,sub_nonpos,sub_eq_add_neg] using
      (sub_nonpos.mpr h : sqDist (W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.witness j)) (W.centers i)-sqDist (W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.witness j)) (W.centers k)≤0)
  · intro j hj i k hi hk
    have large:=(safe.2 _ (List.getElem_mem hj)).2
    have left:=(W.at_face j hj i hi).2 k (large k hk)
    have right:=(W.at_face j hj k hk).2 i (large i hi)
    have eq:=le_antisymm left right
    simp [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.difference,Form.Rule.holds,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,eq]

def Receives (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) := ∃ t∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.bank,∃ x y : Fin n,
  x≠y ∧ Q\shell Q (positiveOwners d) D.labels.1={x,y} ∧ Drawn C t x y ∧
  ∀ b : Bool,∃ s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row,∃ W : Contacts C t x y b s,∃ fee∈s.rules,¬fee.holds W.centers

theorem source (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (inner : Inner D Q) (adjacent : Adjacent D Q)
    (ec : (origins D hb).card=2) : Receives C:=by
  rcases from_original C M cap inner adjacent ec with small|found
  · exact (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.TwinFive.excludes C M A C.patch coarse cap hn inner ec small).elim
  obtain ⟨t,hit,x,y,distinct,deep,_,_,chords,_,drawn⟩:=found
  refine ⟨t,hit,x,y,distinct,deep,drawn,?_⟩
  intro b
  obtain ⟨s,chart⟩:=select C M A hn full coarse cap t hit drawn (chords hb ec).1 distinct b (two_site_disk inner deep)
  obtain ⟨W⟩:=contacts C M cap t hit drawn chart
  refine ⟨s,W,?_⟩
  by_contra! all
  exact DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.impossible s W.active W.centers all
end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed
