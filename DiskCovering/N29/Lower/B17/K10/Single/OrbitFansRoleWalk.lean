module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRolePhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.Exact.Interval Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct

def matrix (j:Bool) (r:Fin 4):Matrix 63:=Vector.ofFn fun a=>Vector.ofFn fun b=>fees j r a b
def shortPath (base:Matrix 63) : List Bool→Matrix 63
  | [a]=>matrix a 0
  | [a,b]=>compose (matrix a 2) (matrix b 1)
  | [a,b,c]=>compose (matrix a 2) (compose (matrix b 3) (matrix c 1))
  | _=>base

private theorem matrix_value (j : Bool) (r : Fin 4) (a b : Bin) :
    value (matrix j r) a b = fees j r a b := by
  change ((Vector.ofFn fun i => Vector.ofFn fun k => fees j r i k)[a.val])[b.val] = _
  simp only [Vector.getElem_ofFn]

private theorem join_le (A B:Matrix 63) (x y z:Bin):
    (value (compose A B) x z:ℝ)≤(value A x y:ℝ)+(value B y z:ℝ):=by exact_mod_cast compose_le A B x y z

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
attribute [local irreducible] fees in
theorem bounded (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative)
    (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (T:Orientation D.labels)
    (pos:∀f,0<tripleArea d (T.val f)) (x:Owner→Bin) (fit:∀i,Contains (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port.owner (x i)) (realRadius D hb i))
    (L:List Owner) (a b:Owner) (z:Fin n) (ch:chain a L b=true)
    (real:∀i∈L,E.origin+i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb) ∧ C.ears.w (E.origin+i)=z)
    (base:Matrix 63)
    (basePrice:(value base (x (E.origin+a)) (x (E.origin+b)):ℝ)≤(unit:ℝ)*(L.map (originalFee C E T)).sum):
    (value (shortPath base (L.map (fun i=>decide (i=0)))) (x (E.origin+a)) (x (E.origin+b)):ℝ)≤
      (unit:ℝ)*(L.map (originalFee C E T)).sum:=by
  let X:=fun k=>x (E.origin+k);let p:=fun k:Owner=>corners D hb C.ears (E.origin+k)
  let fee:=originalFee C E T
  let mat:=fun (k:Owner) (r:Fin 4)=>matrix (decide (k=0)) r
  have paid (i:Owner) (m:i∈L) (r:Fin 4):
      (value (mat i r) (X i) (X (next i)):ℝ)≤
        (unit:ℝ)*(fee i-((if left r then (p i).1 else 0)+(if right r then (p i).2 else 0))/5):=by
    have h:=actual C.toTour.toChart M coarse cap T pos x fit (E.origin+i) (real i m).1 r
    simpa only [mat,matrix_value,originalFee,corrected,X,p,fee,(transport E i).2.1,(transport E i).2.2] using h
  have seam (i j:Owner) (im:i∈L) (jm:j∈L) (eq:next i=j):(p i).2+(p j).1=0:=by
    exact actual_pair C.toTour.toChart M coarse cap (E.origin+i) (E.origin+j) (real i im).1 (real j jm).1
      ((transport E i).2.1.trans (congrArg (E.origin+·) eq)) ((real i im).2.trans (real j jm).2.symm)
  cases L with
  | nil=>exact basePrice
  | cons i tail=>
    obtain ⟨start,rest⟩:=Bool.and_eq_true_iff.mp ch
    have eq:i=a:=of_decide_eq_true start
    subst a
    cases tail with
    | nil=>
      have endAt:next i=b:=of_decide_eq_true rest
      simpa [shortPath,←endAt,mat,X,left,right,fee] using paid i (by simp) 0
    | cons j tail=>
      obtain ⟨same,steps⟩:=Bool.and_eq_true_iff.mp rest
      have nextJ:next i=j:=(of_decide_eq_true same).symm
      have first:=paid i (by simp) 2
      have hinge:=seam i j (by simp) (by simp) nextJ
      cases tail with
      | nil=>
        have endAt:next j=b:=of_decide_eq_true steps
        have hd:=paid j (by simp) 1
        rw [endAt] at hd;rw [nextJ] at first
        have h:=join_le (mat i 2) (mat j 1) (X i) (X j) (X b)
        change (value (compose (mat i 2) (mat j 1)) (X i) (X b):ℝ)≤(unit:ℝ)*([i,j].map fee).sum
        norm_num [left,right] at first hd
        simp only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero]
        nlinarith only [h,first,hd,congrArg (fun y:ℝ=>(unit:ℝ)*y) hinge]
      | cons k others=>
        cases others with
        | cons l tail=>exact basePrice
        | nil=>
          obtain ⟨join,last⟩:=Bool.and_eq_true_iff.mp steps
          have nextK:next j=k:=(of_decide_eq_true join).symm
          have endAt:next k=b:=of_decide_eq_true last
          have middle:=paid j (by simp) 3
          have close:=paid k (by simp) 1
          have pivot:=seam j k (by simp) (by simp) nextK
          rw [nextJ] at first;rw [nextK] at middle;rw [endAt] at close
          have m:=join_le (mat j 3) (mat k 1) (X j) (X k) (X b)
          have h:=join_le (mat i 2) (compose (mat j 3) (mat k 1)) (X i) (X j) (X b)
          change (value (compose (mat i 2) (compose (mat j 3) (mat k 1))) (X i) (X b):ℝ)≤(unit:ℝ)*([i,j,k].map fee).sum
          norm_num [left,right] at first middle close
          simp only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero]
          nlinarith only [h,m,first,middle,close,congrArg (fun y:ℝ=>(unit:ℝ)*y) hinge,congrArg (fun y:ℝ=>(unit:ℝ)*y) pivot]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
