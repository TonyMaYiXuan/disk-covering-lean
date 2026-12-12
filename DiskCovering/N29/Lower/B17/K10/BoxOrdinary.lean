module

public import DiskCovering.N29.Lower.B17.K10.BoxWheel
meta import DiskCovering.N29.Lower.B17.K10.BoxWheel

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length length_vsub_triangle vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {T : Placed D src}

structure Window where
  lo : Vector Int 11
  hi : Vector Int 11
  deriving DecidableEq,Inhabited

def inside (B : Window) (w : List Int) : Prop := ∀ k : Fin 11,B.lo.get k≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w k.val ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w k.val≤B.hi.get k
structure Leg where
  a : Nat
  b : Nat
  cost : Nat
  deriving DecidableEq,Inhabited
def Priced (p : Nat→Point) (r : ℝ) (l : Leg) : Prop:=length (vsub (p l.a) (p l.b))≤(l.cost:ℝ)*r
def unit (a b : Nat) : Leg:=⟨a,b,1⟩
def bracket (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Fin 11:=⟨(t.val+1)%10,by omega⟩
def seam (B : Window) (e t : Central.Classification.SeventeenCentral.Annular.ShellSlot) : List Leg :=
  let s:=e+t;let k:=bracket t
  let l:=B.lo.get k;let width:=B.hi.get k-l
  [unit (63+s.val) (34+s.val),unit (63+s.val) (34+(s+1).val)] ++
    (if width≤4 then [⟨63+s.val,rim (2*l+width),width.toNat+1⟩] else [])

theorem original_seam (P : Drawn T) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    let z:=63+(ear src+t).val
    (length (vsub (P.points z) (P.points (34+(ear src+t).val)))≤r ∧
    length (vsub (P.points z) (P.points (34+(ear src+t+1).val)))≤r) ∧
    length (vsub (P.points z) (P.points (rim (2*DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read T.word (bracket t).val))))≤r := by
  let e:=ear src;let i:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.rimId e t
  have row:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.seam_row T.pattern e t T.word
  have left:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P i (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.shell (e+t)) (by rw [row];simp)
  have right:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P i (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.shell (e+t+1)) (by rw [row];simp)
  have spoke:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P i (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.owner (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.rimRead T.word t)) (by rw [row];simp)
  have bounds : ∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.shell j).val=17+j.val:=by decide
  have cut (a : Int) : (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.owner a).val=(a%17).toNat:=by
    apply Nat.mod_eq_of_lt;omega
  simp only [i,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.rimId,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.center,bounds,cut,←Nat.add_assoc] at left right spoke
  refine ⟨⟨left,right⟩,?_⟩;rw [rim_even];exact spoke

theorem seam_paid (P : Drawn T) (hr : 0≤r) (B : Window) (inB : inside B T.word) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (q : Leg)
    (mem : q∈seam B (ear src) t) : Priced P.points r q := by
  let k:=bracket t;let l:= B.lo.get k;let u:= B.hi.get k;let z:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read T.word k.val
  let width:=u-l
  have walls:=inB k
  have positive : 0≤width:=by dsimp [width,u,l];omega
  obtain ⟨⟨a,b⟩,c⟩:=original_seam P t
  rcases List.mem_append.mp mem with base|var
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at base;rcases base with rfl|rfl
    · simpa only [Priced,unit,Nat.cast_one,one_mul] using a
    · simpa only [Priced,unit,Nat.cast_one,one_mul] using b
  · change q∈(if width≤4 then [_] else []) at var
    split at var
    next within=>
      have id:=List.mem_singleton.mp var;rw [id]
      let mid:=2*l+width
      have diff : -(width.toNat:Int)≤mid-2*z ∧ mid-2*z≤width.toNat:=by dsimp [mid,width,l,u,z] at *;omega
      have travel:=segment rim hr (rim_law P) (2*z) mid width.toNat diff.1 diff.2
      change length (vsub (P.points _) (P.points (rim mid)))≤((width.toNat+1:Nat):ℝ)*r
      rw [Nat.cast_add,Nat.cast_one];linarith only [c,travel,length_vsub_triangle (P.points (63+(ear src+t).val)) (P.points (rim (2*z))) (P.points (rim mid))]
    next=>contradiction

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length length_vsub_triangle vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {T : Placed D src}

def candidates (B : Window) (j : Slot) := Finset.univ.filter fun t : Central.Classification.SeventeenCentral.Annular.ShellSlot=>
  (j.val:Int)+17*((B.lo.get t.castSucc-j.val+16)/17)<B.hi.get t.succ
def starts (A : Finset Central.Classification.SeventeenCentral.Annular.ShellSlot) := (List.finRange 10).filter fun t=>decide (t∈A ∧ t-1∉A)
private theorem consecutive : ∀ (A : Finset Central.Classification.SeventeenCentral.Annular.ShellSlot) (h : Central.Classification.SeventeenCentral.Annular.ShellSlot),starts A=[h] →
    ∀ t∈A,(t-h).val<A.card:=by native_decide

def ordinary (B : Window) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (j : Slot) : List Leg :=
  let A:=candidates B j;let m:=A.card
  match starts A with
  | [h]=>if 1≤m ∧ m≤4 then
      [⟨46+j.val,shell (2*((e+h).val:Int)+(m-1:Nat)),m⟩,unit (46+j.val) (17+j.val),unit (46+j.val) (17+(j+1).val)]
    else []
  | _=>[]

theorem true_sector (_P : Drawn T) (B : Window) (inB : inside B T.word) (j : Slot) :
    ∃ t∈candidates B j,choose T.word j.val=some t.val := by
  let w:=T.word;let W:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w
  have shape:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.geometry T.allowed
  obtain ⟨t,ok,unique⟩:=unique_shell W (j.val:Int) shape.1 shape.2.2.2.2
  refine ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.select ok unique⟩
  have lo:=(inB t.castSucc).1;have hi:=(inB t.succ).2
  change B.lo.get t.castSucc≤W t.val at lo;change W (t.val+1)≤B.hi.get t.succ at hi;omega

theorem actual_ordinary (P : Drawn T) (j : Slot) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (after : 2≤j.val)
    (found : choose T.word j.val=some t.val) :
    let z:=P.points (46+j.val)
    length (vsub z (P.points (17+j.val)))≤r ∧ length (vsub z (P.points (17+(j+1).val)))≤r ∧
      length (vsub z (P.points (34+(ear src+t).val)))≤r := by
  have row:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinary_row T.pattern (ear src) t T.word j after found
  let i:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinaryId j
  have a:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P i (Central.Classification.SeventeenCentral.Annular.o j) (by rw [row];simp)
  have b:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P i (Central.Classification.SeventeenCentral.Annular.o (j+1)) (by rw [row];simp)
  have c:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P i (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.shell (ear src+t)) (by rw [row];simp)
  have ov : ∀ k : Slot,(Central.Classification.SeventeenCentral.Annular.o k).val=k.val:=by decide
  have sv : ∀ k : Central.Classification.SeventeenCentral.Annular.ShellSlot,(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.shell k).val=17+k.val:=by decide
  simpa only [i,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinaryId,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.center,ov,sv,←Nat.add_assoc] using And.intro a (And.intro b c)

theorem assigned (P : Drawn T) (hr : 0≤r) (e s t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (m : Nat) (slot : (t-s).val<m) :
    let z:=2*((e+s).val:Int)+(m-1:Nat)
    length (vsub (P.points (34+(e+t).val)) (P.points (shell z)))≤((m-1:Nat):ℝ)*r := by
  let start:=((e+s).val:Int);let ix:=((t-s).val:Int);let z:=2*start+(m-1:Nat)
  have congruence : ((start+ix)%10).toNat=(e+t).val:=by
    exact (by decide : ∀ e s t : Central.Classification.SeventeenCentral.Annular.ShellSlot,(((((e+s).val:Int)+(t-s).val)%10).toNat)=(e+t).val) e s t
  have raw:=segment shell hr (shell_law P) (2*(start+ix)) z (m-1) (by dsimp [z,ix];omega) (by dsimp [z,ix];omega)
  rw [shell_even,congruence] at raw;exact raw

theorem ordinary_paid (P : Drawn T) (hr : 0≤r) (B : Window) (inB : inside B T.word)
    (j : Slot) (after : 2≤j.val) (q : Leg) (mem : q∈ordinary B (ear src) j) : Priced P.points r q := by
  let A:=candidates B j;let e:=ear src
  obtain ⟨t,inc,found⟩:=true_sector P B inB j
  obtain ⟨lo,hi,leg⟩:=actual_ordinary P j t after found
  unfold ordinary at mem;dsimp only at mem
  split at mem
  next h eq=>
    split at mem
    next limits=>
      have whereAt:=consecutive A h eq t inc
      have travel:=assigned P hr e h t A.card whereAt
      have count : ((A.card-1:Nat):ℝ)+1=A.card:=by exact_mod_cast (by omega : A.card-1+1=A.card)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · change length (vsub (P.points (46+j.val)) (P.points (shell _)))≤(A.card:ℝ)*r
        have tri:=length_vsub_triangle (P.points (46+j.val)) (P.points (34+(e+t).val)) (P.points (shell (2*((e+h).val:Int)+(A.card-1:Nat))))
        nlinarith only [tri,leg,travel,congrArg (fun x : ℝ=>x*r) count]
      · simpa only [Priced,unit,Nat.cast_one,one_mul] using lo
      · simpa only [Priced,unit,Nat.cast_one,one_mul] using hi
    next=>contradiction
  next=>contradiction

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
