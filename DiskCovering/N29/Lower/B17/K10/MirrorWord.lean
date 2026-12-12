module

public import DiskCovering.N29.Lower.B17.K10.SourceOwnerFaces
public import DiskCovering.N29.Lower.B17.K10.AlignedData

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back
def sourceCut : Vector (Fin 10) 11:=#v[1,0,9,8,7,6,5,4,3,2,1]
def bias : Vector Int 11:=#v[2,2,19,19,19,19,19,19,19,19,19]
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
def read (w : List Int) (i : Nat) := w.getD i 0
/-- Reverse the shell tour about shell zero and the owner tour about owner one.
The integer 19 restores the full positive period after crossing the source cut. -/
def reflectedCut (w : List Int) (i : Fin 11) := bias.get i-read w (sourceCut.get i).val
def reverseWord (w : List Int) : List Int :=
  [reflectedCut w 0,reflectedCut w 1,reflectedCut w 2,reflectedCut w 3,reflectedCut w 4,reflectedCut w 5,reflectedCut w 6,reflectedCut w 7,reflectedCut w 8,reflectedCut w 9,reflectedCut w 10]

private theorem ten (g : List Nat) (hn : g.length=10) :
    ∃ a b c d e f h i j k : Nat,g=[a,b,c,d,e,f,h,i,j,k] := by
  rcases g with _|⟨a,g⟩
  · simp at hn
  rcases g with _|⟨b,g⟩
  · simp at hn
  rcases g with _|⟨c,g⟩
  · simp at hn
  rcases g with _|⟨d,g⟩
  · simp at hn
  rcases g with _|⟨e,g⟩
  · simp at hn
  rcases g with _|⟨f,g⟩
  · simp at hn
  rcases g with _|⟨h,g⟩
  · simp at hn
  rcases g with _|⟨i,g⟩
  · simp at hn
  rcases g with _|⟨j,g⟩
  · simp at hn
  rcases g with _|⟨k,g⟩
  · simp at hn
  cases g with
  | nil=>exact ⟨a,b,c,d,e,f,h,i,j,k,rfl⟩
  | cons y g=>simp at hn

theorem belongs {w : List Int} (member : w∈DiskCovering.N29.Lower.B17.B17Unit22.words) : reverseWord w∈DiskCovering.N29.Lower.B17.B17Unit22.words := by
  obtain ⟨g,z,hn,bound,total,off,rfl⟩:=(DiskCovering.N29.Lower.B17.B17Unit22.mem_words w).mp member
  obtain ⟨a,b,c,d,e,f,h,i,j,k,rfl⟩:=ten g hn
  change z<a at off
  apply (DiskCovering.N29.Lower.B17.B17Unit22.mem_words _).mpr
  refine ⟨[a,k,j,i,h,f,e,d,c,b],a-1-z,rfl,?_,?_,?_,?_⟩
  · intro t ht;apply bound t;simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc,or_left_comm,or_comm] using ht
  · simp only [List.sum_cons,List.sum_nil] at total ⊢;omega
  · change a-1-z<a;omega
  · have cast : ((a-(1+z):Nat):Int)=(a:Int)-1-z:=by omega
    simp only [List.sum_cons,List.sum_nil] at total
    norm_num [DiskCovering.N29.Lower.B17.B17Unit22.earWord,DiskCovering.N29.Lower.B17.B17Unit22.cumulative,reverseWord,reflectedCut,bias,sourceCut,Vector.get,read,List.getD,Nat.sub_sub,cast]
    omega

theorem periodic {w : List Int} (member : w∈DiskCovering.N29.Lower.B17.B17Unit22.words) : read w 10=read w 0+17 := by
  obtain ⟨g,z,hn,bound,total,off,rfl⟩:=(DiskCovering.N29.Lower.B17.B17Unit22.mem_words w).mp member
  obtain ⟨a,b,c,d,e,f,h,i,j,k,rfl⟩:=ten g hn
  simp only [List.sum_cons,List.sum_nil] at total
  norm_num [DiskCovering.N29.Lower.B17.B17Unit22.earWord,DiskCovering.N29.Lower.B17.B17Unit22.cumulative,read,List.getD]
  omega

def otherShell (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Central.Classification.SeventeenCentral.Annular.ShellSlot := -i
def otherEdge (j : Slot) : Slot := 1-j

theorem endpoints (w : List Int) (period : read w 10=read w 0+17) (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    ∃ m : Int,m%17=2 ∧ read (reverseWord w) i.val=m-read w ((otherShell i).val+1) ∧
      read (reverseWord w) (i.val+1)=m-read w (otherShell i).val := by
  fin_cases i <;> first | (refine ⟨2,by decide,?_,?_⟩ <;> rfl) |
    (refine ⟨19,by decide,?_,?_⟩ <;> (first | rfl | change 2-read w 0=19-read w 10;omega))

theorem edge_value (j : Slot) (lower : 2≤j.val) : (otherEdge j).val=18-j.val ∧ 2≤(otherEdge j).val :=
  (by decide : ∀ j : Slot,2≤j.val → (otherEdge j).val=18-j.val ∧ 2≤(otherEdge j).val) j lower

def test (w : List Int) (j : Slot) (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Prop :=
  (j.val:Int)+17*((read w i.val-j.val+16)/17)<read w (i.val+1)

theorem test_reverse (w : List Int) (member : w∈DiskCovering.N29.Lower.B17.B17Unit22.words) (j : Slot) (after : 2≤j.val) (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    test (reverseWord w) j i ↔ test w (otherEdge j) (otherShell i) := by
  obtain ⟨m,modulus,low,high⟩:=endpoints w (periodic member) i
  have val:= (edge_value j after).1
  have range:=j.isLt
  unfold test;rw [low,high,val];omega

theorem select {w : List Int} {j : Slot} {s : Central.Classification.SeventeenCentral.Annular.ShellSlot}
    (yes : test w j s) (unique : ∀ i,test w j i → i=s) : choose w j.val=some s.val := by
  cases res : choose w j.val with
  | none=>
    have h:=List.find?_eq_none.mp res s.val (List.mem_range.mpr s.isLt)
    exact False.elim ((by simpa [test,read] using h : ¬test w j s) yes)
  | some i=>
    have hi:=List.mem_range.mp (List.mem_of_find?_eq_some res)
    unfold choose at res
    have hit := List.find?_some res
    have passed : (j.val : ℤ)+17*((w.getD i 0-j.val+16)/17) < w.getD (i+1) 0 :=
      of_decide_eq_true hit
    have eq := unique ⟨i,hi⟩ passed
    exact congrArg some (congrArg Fin.val eq)

theorem choice {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame} {C : Central.Classification.SeventeenCentral.Annular.Course S F}
    (E : EarOffset S F C) (member : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) (j : Slot) (after : 2≤j.val) :
    ∃ s : Central.Classification.SeventeenCentral.Annular.ShellSlot,choose (word E) (otherEdge j).val=some (otherShell s).val ∧
      choose (reverseWord (word E)) j.val=some s.val := by
  let w:=word E;let k:=otherEdge j
  have dec (i : Nat) (small : i≤10) : read w i=wire E i:=by
    simpa only [read,List.getD,Option.getD_some] using congrArg (fun q : Option Int=>q.getD 0) (value_at E ⟨i,by omega⟩)
  have mono : Monotone (wire E):=by apply monotone_nat_of_le_succ;intro i;rw [wire];omega
  obtain ⟨t,valid,only⟩:=DiskCovering.N29.Lower.B17.B17Unit22.unique_shell (wire E) (k.val:Int) (fun _ _ h _=>mono h) (endpoint_distance E)
  have eq (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) : test w k i ↔ (k.val:Int)+17*((wire E i.val-k.val+16)/17)<wire E (i.val+1):=by
    unfold test;rw [dec _ (by have h:=i.isLt;omega),dec _ (by have h:=i.isLt;omega)]
  have one : ∀ i,test w k i → i=t:=fun i h=>only i ((eq _).mp h)
  let s:=otherShell t
  have back : otherShell s=t:=by simp [s,otherShell]
  refine ⟨s,by rw [back];exact select ((eq _).mpr valid) one,select ?_ ?_⟩
  · apply (test_reverse w member j after s).mpr;rw [back];exact (eq _).mpr valid
  · intro i h
    have found:=one _ ((test_reverse w member j after i).mp h)
    simpa only [s,otherShell,neg_neg] using congrArg otherShell found

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back
