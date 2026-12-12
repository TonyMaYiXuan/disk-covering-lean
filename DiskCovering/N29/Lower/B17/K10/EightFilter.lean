module

public import DiskCovering.N29.Lower.B17.K10.EightCuts
public import DiskCovering.N29.Lower.B17.K10.DrawnContacts

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {T : Placed D src}
def owner (v : Int) := Central.Classification.SeventeenCentral.SourceRods.ownerAtCut v
def shell (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) := Central.Classification.SeventeenCentral.SourceRods.shellAt s.val
def turn (v : Int) : Slot:=⟨(v%17).toNat,by omega⟩
def center {P : Drawn T} (site : Fin 29) := P.points (17+site.val)

theorem face_pay (P : Drawn T) (i : Fin 39) (a : Fin 29) (m : a∈Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern (ear src) T.word) i) :
    length (vsub (P.points (46+i.val)) (center (P:=P) a))≤r :=
  DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.face P.as_general i a m

theorem ring_pay (P : Drawn T) (i : Slot) (a : Fin 29) (atEnd : a=Central.Classification.SeventeenCentral.Annular.o i ∨ a=Central.Classification.SeventeenCentral.Annular.o (i+1)) :
    length (vsub (P.points i.val) (center (P:=P) a))≤r :=
  DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.adjacent P.as_general i a atEnd

theorem triple (P : Drawn T) (i : Fin 39) (a b : Fin 29) (j : Slot)
    (m : a∈Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern (ear src) T.word) i)
    (q : b∈Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern (ear src) T.word) i) (atEnd : a=Central.Classification.SeventeenCentral.Annular.o j ∨ a=Central.Classification.SeventeenCentral.Annular.o (j+1)) :
    length (vsub (P.points j.val) (center (P:=P) b))≤3*r :=
  DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.three P.as_general i a b j m q atEnd

def rimId (e t : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Fin 39:=⟨17+(e+t).val,by have h:=(e+t).isLt;omega⟩
def rimRead (w : List Int) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) :=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w ((t.val+1)%10)
theorem seam_row (k : Fin 471) (e t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) :
    Central.Classification.SeventeenCentral.SourceRods.row (packet k e w) (rimId e t)={shell (e+t),shell (e+t+1),owner (rimRead w t)} := by
  have perm : ((e+t).val+10-e.val)%10=t.val:= (by decide : ∀ e t : Central.Classification.SeventeenCentral.Annular.ShellSlot,((e+t).val+10-e.val)%10=t.val) e t
  have near := (e+t).isLt
  have low : ¬17+(e+t).val<17:=by omega
  have hi : 17+(e+t).val<27:=by omega
  simp only [Central.Classification.SeventeenCentral.SourceRods.row,rimId,ite_eq_right low,ite_eq_left hi,Nat.add_sub_cancel_left,perm,show (packet k e w).single=true from rfl,
    show (packet k e w).ear=e from rfl,ite_true,cut_read]
  change {Central.Classification.SeventeenCentral.SourceRods.shellAt (e+t).val,Central.Classification.SeventeenCentral.SourceRods.shellAt ((e+t).val+1),_}=_
  have ident : ∀ s : Central.Classification.SeventeenCentral.Annular.ShellSlot,Central.Classification.SeventeenCentral.SourceRods.shellAt (s.val+1)=shell (s+1):=by decide
  rw [ident];rfl

theorem same_owner (a : Int) : owner a=Central.Classification.SeventeenCentral.Annular.o (turn a) := by
  change Central.Classification.SeventeenCentral.SourceRods.site (a%17).toNat=Central.Classification.SeventeenCentral.Annular.o _
  apply Fin.ext;change (a%17).toNat%29=(a%17).toNat
  apply Nat.mod_eq_of_lt;omega

theorem seam_end (P : Drawn T) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (x : Int)
    (edge : x=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read T.word t.val-1 ∨ x=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read T.word t.val ∨
      x=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read T.word (t.val+1)-1 ∨ x=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read T.word (t.val+1)) :
    length (vsub (P.points (turn x).val) (center (P:=P) (shell (ear src+t))))≤3*r := by
  let e:=ear src;let w:=T.word;let l:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w t.val;let h:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w (t.val+1)
  have eu (a b : Int) (modulus : a%17=b%17) : owner a=owner b:=by simp only [owner,Central.Classification.SeventeenCentral.SourceRods.ownerAtCut,modulus]
  have touch (a : Int) (eb : x=a-1 ∨ x=a) : owner a=Central.Classification.SeventeenCentral.Annular.o (turn x) ∨ owner a=Central.Classification.SeventeenCentral.Annular.o (turn x+1):=by
    rw [same_owner];rcases eb with eq|rfl
    · right;congr 1;apply Fin.ext;change (a%17).toNat=((x%17).toNat+1)%17;omega
    · exact Or.inl rfl
  have back : ((t-1).val+1)%10=t.val:=(by decide : ∀ t : Central.Classification.SeventeenCentral.Annular.ShellSlot,((t-1).val+1)%10=t.val) t
  have left : owner (rimRead w (t-1))=owner l:=by simp only [rimRead,back,l]
  have right : owner (rimRead w t)=owner h:=by
    by_cases last : t.val=9
    · apply eu
      change DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w ((t.val + 1) % 10) % 17 = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w (t.val + 1) % 17
      rw [last]
      change DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 0 % 17 = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 10 % 17
      rw [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.periodic (w := w) T.allowed]
      omega
    · rw [rimRead, Nat.mod_eq_of_lt (by have q := t.isLt; omega)]
  by_cases atLeft : x=l-1 ∨ x=l
  · apply triple P (rimId e (t-1)) (owner l) _ _ _ _ (touch l atLeft)
    · rw [seam_row,left];simp
    · rw [seam_row]
      simp [show ear src + (t - 1) + 1 = ear src + t by abel]
  · have last : x=h-1 ∨ x=h:=by rcases edge with eq|eq|eq|eq <;> first | exact (atLeft (Or.inl eq)).elim | exact (atLeft (Or.inr eq)).elim | exact Or.inl eq | exact Or.inr eq
    apply triple P (rimId e t) (owner h) _ _ _ _ (touch h last)
    · rw [seam_row,right];simp
    · rw [seam_row];simp

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
end

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {T : Placed D src}
def ordinaryId (j : Slot) : Fin 39:=⟨j.val,by have z:=j.isLt;omega⟩
theorem ordinary_row (k : Fin 471) (e t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) (j : Slot) (big : 2≤j.val)
    (found : choose w j.val=some t.val) :
    Central.Classification.SeventeenCentral.SourceRods.row (packet k e w) (ordinaryId j)={Central.Classification.SeventeenCentral.Annular.o j,Central.Classification.SeventeenCentral.Annular.o (j+1),shell (e+t)} := by
  have seen:=(choose_read k e w j.val).trans found
  have h₀ : j.val≠0:=by omega
  have h₁ : j.val≠1:=by omega
  have base : ∀ j : Slot,Central.Classification.SeventeenCentral.SourceRods.site j.val=Central.Classification.SeventeenCentral.Annular.o j ∧ Central.Classification.SeventeenCentral.SourceRods.site ((j.val+1)%17)=Central.Classification.SeventeenCentral.Annular.o (j+1):=by decide
  have core : ∀ e t : Central.Classification.SeventeenCentral.Annular.ShellSlot,Central.Classification.SeventeenCentral.SourceRods.shellAt (e.val+t.val)=shell (e+t):=by decide
  simp only [Central.Classification.SeventeenCentral.SourceRods.row,ordinaryId,ite_eq_left j.isLt,show (packet k e w).single=true from rfl,
    show (packet k e w).ear=e from rfl,h₀,h₁,decide_false,Bool.and_false,ite_false,Bool.false_eq_true,seen,Option.getD_some,
    (base j).1,(base j).2,core]

theorem ear_face (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) :
    Central.Classification.SeventeenCentral.SourceRods.row (packet k e w) 1={shell e,Central.Classification.SeventeenCentral.Annular.o 0,Central.Classification.SeventeenCentral.Annular.o 2}:=by rfl

theorem anchor_to_shell (P : Drawn T) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (x : Int)
    (a : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read T.word t.val-1≤x) (b : x≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read T.word (t.val+1)) :
    length (vsub (P.points (turn x).val) (center (P:=P) (shell (ear src+t))))≤3*r := by
  let w:=T.word;let e:=ear src;let j:=turn x
  let l:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w t.val;let u:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w (t.val+1)
  by_cases ends : x=l-1 ∨ x=l ∨ x=u-1 ∨ x=u
  · exact seam_end P t x ends
  change l-1≤x at a;change x≤u at b
  have lo : l<x:=by omega
  have hi : x<u-1:=by omega
  by_cases big : 2≤j.val
  · have found := sector (w := w) T.allowed t x lo.le (by change x < u; omega)
    have row:=ordinary_row T.pattern e t w j big found
    exact triple P (ordinaryId j) (Central.Classification.SeventeenCentral.Annular.o j) (shell (e+t)) j
      (by rw [row];simp) (by rw [row];simp) (Or.inl rfl)
  · have shape:=geometry T.allowed
    have left:=shape.1 0 t.val (by omega) (by have q:=t.isLt;omega)
    have right:=shape.1 (t.val+1) 10 (by have q:=t.isLt;omega) (by omega)
    change DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 0≤l at left;change u≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 10 at right
    have lower:=shape.2.1;have upper:=shape.2.2.1;have early:=shape.2.2.2.1;have endEq:=shape.2.2.2.2
    change -2≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 0 at lower;change DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 0≤0 at upper
    change 2≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 1 at early;change DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 10=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 0+17 at endEq
    have small : (x%17).toNat<2:=Nat.lt_of_not_ge big
    have within : x=0 ∨ x=1:=by omega
    have base : t=0:=by
      by_contra ne
      have pos : 1≤t.val:=by by_contra! bad;exact ne (Fin.ext (by omega))
      have order:=shape.1 1 t.val pos (by have q:=t.isLt;omega)
      change DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 1≤l at order;omega
    subst t;rw [add_zero]
    have row:=ear_face T.pattern e w
    rcases within with zero|one
    · have eq : j=0:=by apply Fin.ext;change (x%17).toNat=0;rw [zero];decide
      exact triple P 1 (Central.Classification.SeventeenCentral.Annular.o 0) (shell e) j (by rw [row];simp) (by rw [row];simp) (Or.inl (by rw [eq]))
    · have eq : j=1:=by apply Fin.ext;change (x%17).toNat=1;rw [one];decide
      exact triple P 1 (Central.Classification.SeventeenCentral.Annular.o 2) (shell e) j (by rw [row];simp) (by rw [row];simp) (Or.inr (by rw [eq];rfl))

def hits (w : List Int) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (j : Slot) : Bool :=
  let l:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w t.val-1
  let h:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w (t.val+1)
  decide ((j.val:Int)+17*((l-j.val+16)/17)≤h)

theorem hits_sound (P : Drawn T) {t : Central.Classification.SeventeenCentral.Annular.ShellSlot} {j : Slot} (hit : hits T.word t j=true) :
    length (vsub (P.points j.val) (center (P:=P) (shell (ear src+t))))≤3*r := by
  let l:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read T.word t.val-1
  let x:=(j.val:Int)+17*((l-j.val+16)/17)
  have low : l≤x:=by dsimp [x];omega
  have same : turn x=j:=by apply Fin.ext;change (x%17).toNat=j.val;have q:=j.isLt;dsimp [x];omega
  simpa only [same] using anchor_to_shell P t x low (of_decide_eq_true hit)

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {T : Placed D src}

def shared (k : Fin 471) (a b : Central.Classification.SeventeenCentral.Annular.ShellSlot) := (List.finRange 12).any fun j=>
  decide (Fin.castAdd 2 a∈Central.Classification.SeventeenCentral.Network.faceAt k j ∧ Fin.castAdd 2 b∈Central.Classification.SeventeenCentral.Network.faceAt k j)

theorem central_pair (P : Drawn T) (a b : Central.Classification.SeventeenCentral.Annular.ShellSlot) (both : shared T.pattern a b=true) :
    length (vsub (center (P:=P) (shell a)) (center (P:=P) (shell b)))≤2*r := by
  obtain ⟨j,_,eq⟩:=List.any_eq_true.mp both;obtain ⟨left,right⟩:=of_decide_eq_true eq
  let i : Fin 39:=⟨27+j.val,by have h:=j.isLt;omega⟩
  have ids : ∀ s : Central.Classification.SeventeenCentral.Annular.ShellSlot,Central.Classification.SeventeenCentral.Annular.inner (Fin.castAdd 2 s)=shell s:=by decide
  have atShell (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (m : Fin.castAdd 2 s∈Central.Classification.SeventeenCentral.Network.faceAt T.pattern j) :
      shell s∈Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern (ear src) T.word) i:=by
    rw [show Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern (ear src) T.word) i=_ from row_center _ _ _ j,source_order]
    exact Finset.mem_image.mpr ⟨_,m,ids s⟩
  have l:=face_pay P i _ (atShell a left);rw [length_vsub_swap] at l
  have q:=face_pay P i _ (atShell b right)
  linarith only [l,q,length_vsub_triangle (center (P:=P) (shell a)) (P.points (46+i.val)) (center (P:=P) (shell b))]

def criterion (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) (a b : Central.Classification.SeventeenCentral.Annular.ShellSlot) (j : Slot) (m : Nat) :=
  decide (a.val<b.val ∧ (m=8 ∨ m=9)) && shared k a b && hits w (a-e) j && hits w (b-e) (j+(m:Slot))

theorem no_shortcut (P : Drawn T) (cap : r≤(Root.cap:ℝ)) (a b : Central.Classification.SeventeenCentral.Annular.ShellSlot) (j : Slot) (m : Nat) :
    criterion T.pattern (ear src) T.word a b j m=false := by
  cases h : criterion T.pattern (ear src) T.word a b j m with
  | false=>rfl
  | true=>
    simp only [criterion,Bool.and_eq_true] at h
    obtain ⟨⟨⟨condition,both⟩,first⟩,last⟩:=h
    have mode:=(of_decide_eq_true condition).2
    have l:=hits_sound P first;have q:=hits_sound P last
    have eqA : ear src+(a-ear src)=a:=by abel
    have eqB : ear src+(b-ear src)=b:=by abel
    rw [eqA] at l;rw [eqB,length_vsub_swap] at q
    have pay:=central_pair P a b both
    have sum:=length_vsub_triangle (P.points j.val) (center (P:=P) (shell a)) (P.points (j+(m:Slot)).val)
    have remain:=length_vsub_triangle (center (P:=P) (shell a)) (center (P:=P) (shell b)) (P.points (j+(m:Slot)).val)
    have forbidden:=opposite P.winds cap j.val m mode
    have stop : (j+(m:Slot)).val=(j.val+m)%17:=by
      change (j.val+m%17)%17=(j.val+m)%17;omega
    rw [Nat.mod_eq_of_lt j.isLt,←stop] at forbidden
    exact False.elim (by linarith only [l,q,pay,sum,remain,forbidden])

/-- The original ordered pair and anchor witness test, over the same finite domain as the provider's two cyclic bit rotations. -/
def gate (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) :=
  (List.finRange 10).any fun a=>(List.finRange 10).any fun b=>(List.finRange 17).any fun j=>
    criterion k e w a b j 8 || criterion k e w a b j 9

theorem survives (P : Drawn T) (cap : r≤(Root.cap:ℝ)) : gate T.pattern (ear src) T.word=false := by
  cases r : gate T.pattern (ear src) T.word with
  | false=>rfl
  | true=>
    obtain ⟨a,_,yes⟩:=List.any_eq_true.mp r
    obtain ⟨b,_,yes⟩:=List.any_eq_true.mp yes
    obtain ⟨j,_,yes⟩:=List.any_eq_true.mp yes
    rw [no_shortcut P cap a b j 8, no_shortcut P cap a b j 9] at yes
    change false = true at yes
    cases yes

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
