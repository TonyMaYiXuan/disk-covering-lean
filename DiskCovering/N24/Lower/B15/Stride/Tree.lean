module

public import DiskCovering.N24.Lower.B15.Stride.Cells
public import DiskCovering.N24.Lower.B15.Stride.BranchData
public import DiskCovering.N24.Lower.B15.Rings.LayoutData.Bank
meta import DiskCovering.N24.Lower.B15.Stride.Cells
meta import DiskCovering.N24.Lower.B15.Stride.BranchData
meta import DiskCovering.N24.Lower.B15.Rings.LayoutData.Bank

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.Tree
open DiskCovering.N24.Lower.B15.Stride.Cells

abbrev Key := Fin 2394
def reg (k : Key) (p : ℕ) := (DiskCovering.N24.Lower.B15.Stride.Branches.roots.getD (2*k.val+p) 0).toNat
def val (i p : ℕ) := (DiskCovering.N24.Lower.B15.Stride.Branches.nodes.getD (4*i+p) 0).toNat
def leaf (i : ℕ) : Cell := ⟨val i 1%2683,by omega⟩
def first : ℕ→ℕ→Cell
  | 0,i=>leaf i
  | d+1,i=>if val i 0=0 then leaf i else first d (val i 2)
def seed (k : Key) := first 6 (reg k 1)
def forkOK (c : Cell) : ℕ→ℕ→List ℕ→Bool
  | 0,_,_=>false
  | d+1,i,history=>
    if val i 0=0 then
      let f:=leaf i
      decide (cellWord f 0=cellWord c 0 ∧ cellWord f 1=cellWord c 1 ∧ m f=m c ∧ path f=history)
    else
      let e:=val i 1
      decide (e/8<e%8 ∧ e%8<m c) &&
        (forkOK c d (val i 2) (history++[2*e]) && forkOK c d (val i 3) (history++[2*e+1]))

private theorem checked : ∀ k : Key,
    Rings.LayoutData.Layout.Data.stride[k.val]?=some (reg k 0) ∧ reg k 0=strideKey (seed k) ∧
    forkOK (seed k) 6 (reg k 1) []=true := by native_decide
private theorem size : Rings.LayoutData.Layout.Data.stride.size=2394 := by native_decide

def lookup {n k : ℕ} (registered : Rings.LayoutData.Layout.Data.stride[n]?=some k) : Key :=
  ⟨n,by rw [←size];by_contra! h;rw [getElem?_neg _ _ (by omega)] at registered;cases registered⟩

theorem seed_key {n k : ℕ} (registered : Rings.LayoutData.Layout.Data.stride[n]?=some k) :
    strideKey (seed (lookup registered))=k := by
  obtain ⟨physical,eq,_⟩:=checked (lookup registered)
  change Rings.LayoutData.Layout.Data.stride[n]?=some _ at physical
  rw [registered] at physical
  exact eq.symm.trans (Option.some.inj physical).symm

private theorem root_eq {f c : Cell} (dims : m f=m c) (same : cellWord f 1=cellWord c 1) :
    root f=root c := by
  have w : word f=word c:=funext fun j=>by rw [word,word,same]
  have hd : host f=host c:=by funext j;simp only [host,w]
  have step : steps f=steps c:=by funext j;simp only [steps,dims,w,hd]
  have cp : cap f=cap c:=by funext j;simp only [cap,step]
  funext h j
  unfold root
  rw [dims, cp]

noncomputable section
private theorem descend (c : Cell) (y : ℕ→ℝ) (d i : ℕ) (past : List ℕ)
    (pass : forkOK c d i past=true) (current : Realizes (m c) (past.foldl child (root c)) y) :
    ∃ f : Cell,cellWord f 0=cellWord c 0 ∧ cellWord f 1=cellWord c 1 ∧ m f=m c ∧
      Realizes (m f) (vertex f) y := by
  induction d generalizing past i with
  | zero=>simp [forkOK] at pass
  | succ d ih=>
    by_cases l:val i 0=0
    · simp only [forkOK,ite_eq_left l,decide_eq_true_eq] at pass
      obtain ⟨key,w,dim,moves⟩:=pass
      refine ⟨leaf i,key,w,dim,?_⟩
      simpa only [vertex,moves,dim,root_eq dim w] using current
    · simp only [forkOK,ite_eq_right l,Bool.and_eq_true_iff,decide_eq_true_eq] at pass
      obtain ⟨⟨ord,hi⟩,left,right⟩:=pass
      let e:=val i 1
      let a : Fin (m c):=⟨e/8,lt_trans ord hi⟩
      let b : Fin (m c):=⟨e%8,hi⟩
      have ne : a≠b:=fun eq=>ord.ne (congrArg Fin.val eq)
      rcases bisect a b ne current with one|two
      · apply ih (val i 2) (past++[2*e]) left
        have u:(2*e)/16=a.val:=by dsimp only [a];omega
        have v:(2*e)/2%8=b.val:=by dsimp only [b];omega
        have sg:(2*e)%2=0:=by omega
        simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil,child,u,v,sg,show ((0 : ℕ) == 1) = false by decide] using one
      · apply ih (val i 3) (past++[2*e+1]) right
        have u:(2*e+1)/16=a.val:=by dsimp only [a];omega
        have v:(2*e+1)/2%8=b.val:=by dsimp only [b];omega
        have sg:(2*e+1)%2=1:=by omega
        simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil,child,u,v,sg,show ((1 : ℕ) == 1) = true by decide] using two

theorem select (k : Key) (y : ℕ→ℝ) (rootWitness : Realizes (m (seed k)) (root (seed k)) y) :
    ∃ f : Cell,cellWord f 0=cellWord (seed k) 0 ∧ cellWord f 1=cellWord (seed k) 1 ∧
       m f=m (seed k) ∧ Realizes (m f) (vertex f) y :=
  descend _ y 6 (reg k 1) [] (checked k).2.2 rootWitness

end
end DiskCovering.N24.Lower.B15.Stride.Tree
