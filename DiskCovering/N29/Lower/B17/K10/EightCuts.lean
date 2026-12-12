module

public import DiskCovering.N29.Lower.B17.K10.EightPaths

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
noncomputable section

private theorem forward_step (g : List Nat) (z : Int) {i : Nat} (bound : i<g.length) :
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read (cumulative z g) i≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read (cumulative z g) (i+1) := by
  induction g generalizing z i with
  | nil=>simp at bound
  | cons a t ih=>
    cases i with
    | zero=>cases t <;> simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read,cumulative,List.getD]
    | succ i=>
      have enough : i<t.length:=by simpa using bound
      simpa [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read,cumulative,List.getD] using ih (z+a) enough

theorem geometry {w : List Int} (member : w∈words) :
    (∀ a b : Nat,a≤b → b≤10 → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w a≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w b) ∧
    -2≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 0 ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 0≤0 ∧ 2≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 1 ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 10=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 0+17 := by
  have period:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.periodic member
  obtain ⟨g,z,len,bnd,total,off,eq⟩:=(mem_words w).mp member
  cases g with
  | nil=>simp at len
  | cons a g=>
    have az : z<a:=by simpa [List.getD] using off
    have a3:=bnd a (by simp)
    have wEq : w=cumulative (-(z:Int)) ((a+1)::g):=eq.symm
    refine ⟨?_,?_,?_,?_,period⟩
    · intro i j ij;induction j,ij using Nat.le_induction with
      | base=>intro _;exact le_rfl
      | succ k ik ih=>
        intro j10;apply (ih (by omega)).trans;rw [wEq];apply forward_step
        simp only [List.length_cons] at len ⊢;omega
    · rw [wEq];change -2≤-(z:Int);omega
    · rw [wEq];change -(z:Int)≤0;omega
    · rw [wEq];cases g <;> change (2:Int)≤ -(z:Int)+(a+1:Nat) <;> omega

theorem sector {w : List Int} (member : w∈words) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (x : Int)
    (lo : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w t.val≤x) (hi : x<DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w (t.val+1)) :
    choose w (x%17).toNat=some t.val := by
  let j : Slot:=⟨(x%17).toNat,by omega⟩
  let R:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w
  have bounds:=geometry member
  have walls : R 0≤R t.val ∧ R (t.val+1)≤R 10:=
    ⟨bounds.1 _ _ (by omega) (by have h:=t.isLt;omega),bounds.1 _ _ (by have h:=t.isLt;omega) (by omega)⟩
  have cycle : R 10=R 0+17:=bounds.2.2.2.2
  obtain ⟨s,yes,only⟩:=unique_shell R (j.val:Int) bounds.1 cycle
  have testT : (j.val:Int)+17*((R t.val-j.val+16)/17)<R (t.val+1):=by
    change ((x%17).toNat:Int)+17*((R t.val-(x%17).toNat+16)/17)<R (t.val+1)
    change R t.val≤x at lo;change x<R (t.val+1) at hi;omega
  have named:=only t testT
  have good : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.test w j t:=testT
  exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.select good (fun a h=>(only a h).trans named.symm)

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
