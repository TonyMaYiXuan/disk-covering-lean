module

public import DiskCovering.N29.Lower.B17.K10.Zero.EightExit
meta import DiskCovering.N29.Lower.B17.K10.Zero.EightExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open scoped Classical Fin.NatCast
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}
theorem seam_edges (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    let f:=P.points (63+t.val); let w:=cuts C.cumulative C.pose
    (length (vsub f (P.points (34+t.val)))≤r ∧ length (vsub f (P.points (34+(t+1).val)))≤r) ∧
      length (vsub f (P.points (rim (2*DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w (t.val+1)))))≤r := by
  let k:=cut C.cumulative C.pose (t.val+1)
  let a:=Central.Classification.SeventeenCentral.Annular.sh t;let b:=Central.Classification.SeventeenCentral.Annular.sh (t+1);let o:=Central.Classification.SeventeenCentral.Annular.o (k:Slot);let idx:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight.seamRow t
  have row : Central.Classification.SeventeenCentral.SourceRods.row (sheet C) idx={a,b,o}:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight.joints C t
  have sides:=And.intro (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.face P idx a (by rw [row];simp)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.face P idx b (by rw [row];simp))
  have spoke:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.face P idx o (by rw [row];simp)
  have suffix : 46+idx.val=63+t.val:=by dsimp [idx,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight.seamRow];omega
  have sh (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) : 17+(Central.Classification.SeventeenCentral.Annular.sh j).val=34+j.val:=(by decide : ∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,17+(Central.Classification.SeventeenCentral.Annular.sh j).val=34+j.val) j
  have ow (j : Slot) : (Central.Classification.SeventeenCentral.Annular.o j).val=j.val:=by rfl
  simp only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.sitePoint, suffix,a,b,sh] at sides
  refine ⟨sides,?_⟩
  rw [show DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read (cuts C.cumulative C.pose) (t.val+1)=(k:Int) from at_cut _ _ t.succ,rim_even]
  have same : (((k:Int)%17).toNat)=(k:Slot).val:=by change (((k:Int)%17).toNat)=k%17;omega
  simpa only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.sitePoint,suffix,o,ow,same] using spoke

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.anchors Central.Classification.SeventeenCentral.SourceRods.row in
theorem rim_steps (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (i : Int) : length (vsub (P.points (rim i)) (P.points (rim (i+1))))≤r := by
  have law : ∀ k : Fin 34,(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.rimSlot k,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.rimSlot (k+1))∈Central.Classification.SeventeenCentral.SourceRods.anchors ∨ (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.rimSlot (k+1),DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.rimSlot k)∈Central.Classification.SeventeenCentral.SourceRods.anchors:=by native_decide
  have leg {z : Nat × Nat} (h : z ∈ Central.Classification.SeventeenCentral.SourceRods.anchors) :
      length (vsub (P.points z.1) (P.points z.2)) ≤ r := by
    apply P.bounds z
    unfold Central.Classification.SeventeenCentral.SourceRods.rods
    exact Finset.mem_union.mpr (Or.inl h)
  simp only [rim, rc_step]
  rcases law (rc i) with l | b
  · exact leg (z := (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.rimSlot (rc i), DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.rimSlot (rc i + 1))) l
  · rw [length_vsub_swap]
    exact leg (z := (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.rimSlot (rc i + 1), DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.rimSlot (rc i))) b

theorem shell_steps (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (i : Int) : length (vsub (P.points (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.shell i)) (P.points (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.shell (i+1))))≤r := by
  have law : ∀ k : Fin 20,∃ t : Central.Classification.SeventeenCentral.Annular.ShellSlot,
      (shellSlot k=34+t.val ∧ shellSlot (k+1)=63+t.val) ∨
      (shellSlot k=63+t.val ∧ shellSlot (k+1)=34+(t+1).val):=by native_decide
  simp only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.shell,sc_step]
  obtain ⟨t,⟨l,u⟩|⟨l,u⟩⟩:=law (sc i)
  · rw [l,u,length_vsub_swap];exact (seam_edges P t).1.1
  · rw [l,u];exact (seam_edges P t).1.2

def seams (B : Window) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) : List Leg :=
  let a:=B.lo.get t.succ;let w:=B.hi.get t.succ-a
  [unit (63+t.val) (34+t.val),unit (63+t.val) (34+(t+1).val)]++
    (if w≤4 then [⟨63+t.val,rim (2*a+w),w.toNat+1⟩] else [])

theorem seam_paid (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (hr : 0≤r) (B : Window) (h : inside B (cuts C.cumulative C.pose))
    (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (q : Leg) (mem : q∈seams B t) : Priced P.points r q := by
  let l:=B.lo.get t.succ;let u:=B.hi.get t.succ;let w:=u-l
  let z:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read (cuts C.cumulative C.pose) (t.val+1)
  have walls : l≤z ∧ z≤u:=h t.succ
  obtain ⟨⟨a,b⟩,spoke⟩:=seam_edges P t
  rcases List.mem_append.mp mem with fixed|extra
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fixed
    rcases fixed with rfl|rfl
    · simpa only [Priced,unit,Nat.cast_one,one_mul] using a
    · simpa only [Priced,unit,Nat.cast_one,one_mul] using b
  · change q∈(if w≤4 then [_] else []) at extra
    split at extra
    next ok=>
      rw [List.mem_singleton.mp extra]
      let mid:=2*l+w
      have steps : -(w.toNat:Int)≤mid-2*z ∧ mid-2*z≤w.toNat:=by dsimp [mid,w];omega
      have chain:=segment rim hr (rim_steps P) (2*z) mid w.toNat steps.1 steps.2
      change length (vsub (P.points (63+t.val)) (P.points (rim mid)))≤((w.toNat+1:Nat):ℝ)*r
      rw [Nat.cast_succ];linarith only [spoke,chain,length_vsub_triangle (P.points (63+t.val)) (P.points (rim (2*z))) (P.points (rim mid))]
    next=>contradiction
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_vsub_triangle vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open scoped Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}
def candidateSet (B : Window) (j : Slot) := Finset.univ.filter fun t : Central.Classification.SeventeenCentral.Annular.ShellSlot=>
  B.lo.get t.castSucc≤(j.val:Int) ∧ (j.val:Int)<B.hi.get t.succ
def choices (B : Window) (j : Slot) := (List.finRange 10).filter (fun t=>decide (t∈candidateSet B j))
def outers (B : Window) (j : Slot) : List Leg :=
  let a:=choices B j
  match a with
  | []=>[]
  | h :: _ =>
    let m:=a.length
    if m≤4 ∧ ∀ t∈a,t.val<h.val+m then
      [⟨46+j.val,shell (2*(h.val:Int)+(m-1:Nat)),m⟩,unit (46+j.val) (17+j.val),unit (46+j.val) (17+(j+1).val)]
    else []

theorem index_low (B : Window) (j : Slot) {h t : Central.Classification.SeventeenCentral.Annular.ShellSlot} {rest : List Central.Classification.SeventeenCentral.Annular.ShellSlot}
    (id : choices B j=h::rest) (member : t∈choices B j) : h.val≤t.val:=by
  have any : ∀ (S : Finset Central.Classification.SeventeenCentral.Annular.ShellSlot) h rest,
      (List.finRange 10).filter (fun i=>decide (i∈S))=h::rest → ∀ t∈S,h.val≤t.val :=by
    intro S
    have ordered : ∀ S : Finset Central.Classification.SeventeenCentral.Annular.ShellSlot,∀ h : Central.Classification.SeventeenCentral.Annular.ShellSlot,
        ((List.finRange 10).filter (fun i=>decide (i∈S))).head?=some h → ∀ t∈S,h.val≤t.val:=by native_decide
    intro h rest shape;apply ordered S h;rw [shape];rfl
  exact any (candidateSet B j) h rest id t (of_decide_eq_true (List.mem_filter.mp member).2)

theorem outer_paid (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (empty : origins D hb=∅) (hr : 0≤r)
    (B : Window) (inB : inside B (cuts C.cumulative C.pose)) (j : Slot) (q : Leg) (mem : q∈outers B j) :
    Priced P.points r q := by
  obtain ⟨t,found,lo,hi⟩:=fit C empty j
  have known : t∈choices B j:=by
    have left:=(inB t.castSucc).1;have right:=(inB t.succ).2
    have l : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read (cuts C.cumulative C.pose) t.val=(cut C.cumulative C.pose t.val:Int):=at_cut _ _ t.castSucc
    have u : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read (cuts C.cumulative C.pose) (t.val+1)=(cut C.cumulative C.pose (t.val+1):Int):=at_cut _ _ t.succ
    change B.lo.get t.castSucc≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read (cuts C.cumulative C.pose) t.val at left
    change DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read (cuts C.cumulative C.pose) (t.val+1)≤B.hi.get t.succ at right
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)⟩
  let i:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinaryId j
  have row:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight.past C empty j t lo hi
  have sh:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.face P i (Central.Classification.SeventeenCentral.Annular.sh t) (by rw [row];simp)
  have ol:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.face P i (Central.Classification.SeventeenCentral.Annular.o j) (by rw [row];simp)
  have ou:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.face P i (Central.Classification.SeventeenCentral.Annular.o (j+1)) (by rw [row];simp)
  have valS : 17+(Central.Classification.SeventeenCentral.Annular.sh t).val=34+t.val:=(by decide : ∀ t : Central.Classification.SeventeenCentral.Annular.ShellSlot,17+(Central.Classification.SeventeenCentral.Annular.sh t).val=34+t.val) t
  have valO : ∀ j : Slot,(Central.Classification.SeventeenCentral.Annular.o j).val=j.val:=by decide
  simp only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.sitePoint,i,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinaryId,valS,valO] at sh ol ou
  let a:=choices B j
  cases order : choices B j with
  | nil=>rw [order] at known;contradiction
  | cons h tail=>
    have lower:=index_low B j order known
    have inList : t∈h::tail:=order ▸ known
    simp only [outers,order] at mem
    split at mem
    next valid=>
      let size:=(h::tail).length;let mid:=2*(h.val:Int)+(size-1:Nat)
      have upper : t.val<h.val+size:=valid.2 t inList
      have budget : ((size-1:Nat):ℝ)+1=(size:ℝ):=by dsimp [size];push_cast;ring
      have bound : -((size-1:Nat):Int)≤mid-2*(t.val:Int) ∧ mid-2*(t.val:Int)≤(size-1:Nat):=by dsimp [mid];omega
      have walk:=segment shell hr (shell_steps P) (2*(t.val:Int)) mid (size-1) bound.1 bound.2
      rw [shell_even,Int.emod_eq_of_lt (by omega) (by have b:=t.isLt;omega),Int.toNat_natCast] at walk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem;rcases mem with rfl|rfl|rfl
      · change length (vsub (P.points (46+j.val)) (P.points (shell mid)))≤(size:ℝ)*r
        nlinarith only [sh,walk,length_vsub_triangle (P.points (46+j.val)) (P.points (34+t.val)) (P.points (shell mid)),
          congrArg (fun x : ℝ=>x*r) budget]
      · simpa only [Priced,unit,Nat.cast_one,one_mul] using ol
      · simpa only [Priced,unit,Nat.cast_one,one_mul] using ou
    next=>contradiction
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open scoped Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}
def rods (k : Fin 471) (B : Window) : List Leg :=
  ((anchors++(List.finRange 10).flatMap (seams B))++(List.finRange 12).flatMap (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.central k))++
    (List.finRange 17).flatMap (outers B)
def form (k : Fin 471) (rec : Row) : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.PriceForm :=
  ⟨((rods k rec.box).zip rec.weights).map priced,rec.scale,rec.ownerPrice,rec.diagonal,rec.compact⟩
def valid (k : Fin 471) (rec : Row) := decide (rec.weights.length=(rods k rec.box).length) && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.budget (form k rec) && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.positive (form k rec)

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.row in
theorem anchored (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (q : Leg) (m : q∈anchors) : Priced P.points r q := by
  have law : ∀ z∈anchors,z.cost=1 ∧ (z.a,z.b)∈Central.Classification.SeventeenCentral.SourceRods.anchors :=by
    intro z mem;obtain ⟨i,_,inc⟩:=List.mem_flatMap.mp mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with rfl|rfl <;> fin_cases i <;> decide
  obtain ⟨one,ad⟩:=law q m
  have rod : (q.a, q.b) ∈ Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row (sheet C)) := by
    unfold Central.Classification.SeventeenCentral.SourceRods.rods
    exact Finset.mem_union.mpr (Or.inl ad)
  simpa only [Priced, one, Nat.cast_one, one_mul] using P.bounds (q.a, q.b) rod

theorem inner (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (j : Fin 12) (q : Leg) (m : q∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.central C.key j) : Priced P.points r q := by
  obtain ⟨v,inside,rfl⟩:=List.mem_map.mp m
  let i : Fin 39:=⟨27+j.val,by have h:=j.isLt;omega⟩
  have actual : Central.Classification.SeventeenCentral.Annular.inner v∈Central.Classification.SeventeenCentral.SourceRods.row (sheet C) i:=by
    rw [show Central.Classification.SeventeenCentral.SourceRods.row (sheet C) i=_ from DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.last_row _ j];exact Finset.mem_image_of_mem _ (of_decide_eq_true (List.mem_filter.mp inside).2)
  have leg:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.face P i (Central.Classification.SeventeenCentral.Annular.inner v) actual
  have id : (Central.Classification.SeventeenCentral.Annular.inner v).val=17+v.val:=(by decide : ∀ t : Fin 12,(Central.Classification.SeventeenCentral.Annular.inner t).val=17+t.val) v
  simpa only [Priced,unit,Nat.cast_one,one_mul,i,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.sitePoint,id,←Nat.add_assoc] using leg

theorem paid (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (empty : origins D hb=∅) (hr : 0≤r) (B : Window)
    (h : inside B (cuts C.cumulative C.pose)) (q : Leg) (mem : q∈rods C.key B) : Priced P.points r q := by
  simp only [rods,List.mem_append] at mem
  rcases mem with ((i|j)|k)|l
  · exact anchored P q i
  · obtain ⟨s,_,got⟩:=List.mem_flatMap.mp j;exact seam_paid P hr B h s q got
  · obtain ⟨s,_,got⟩:=List.mem_flatMap.mp k;exact inner P s q got
  · obtain ⟨s,_,got⟩:=List.mem_flatMap.mp l;exact outer_paid P empty hr B h s q got

theorem excludes (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (empty : origins D hb=∅) (L : CappedMinimum 29 m r v)
    (cap : r≤(Root.cap:ℝ)) (rec : Row) (ok : valid C.key rec=true) (hit : inside rec.box (cuts C.cumulative C.pose)) : False := by
  simp only [valid,Bool.and_eq_true] at ok
  apply DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.exclude_energy_general P L cap (form C.key rec) ok.2 ok.1.2
  apply priced_energy_bound L.covering.1
  intro p mem
  obtain ⟨⟨q,w⟩,member,rfl⟩:=List.mem_map.mp mem
  exact paid P empty L.covering.1 rec.box hit q (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.mem_left member)
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices
