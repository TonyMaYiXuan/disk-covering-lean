module

public import DiskCovering.N29.Lower.B17.K10.Twin.AreaFrame

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (outside)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (index)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open DiskCovering.Energy.Schur.Exact.HermitianSchur Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem evaluate (z : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex→Point) (a : Trio DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex) :
    eval z (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.area (triple a))=value z a:=by
  rcases a with ⟨i,j,k⟩
  simp [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.area,triple,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.cyclePairs,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,value,orient,cross,vsub]; ring

theorem center_stored {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover} {t : Ticket} {x y b s}
    (W : Contacts C t x y b s) (i : V) : W.centers (center i)=coord b d (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.sites C t i):=by
  have h : ∀ a : V,32≤(center a).val ∧ DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.project (center a)=a:=by decide
  rw [W.site _ (by have:= (h i).1;omega),DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.point,ite_eq_right (Nat.not_lt.mpr (h i).1),(h i).2]

theorem side_stored {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover} {t : Ticket} {x y b s}
    (W : Contacts C t x y b s) (j:S) :
    lift3 W.centers (localSide s j)=lift3 (coord b d) (sso C t j):=by
  have ok:=of_decide_eq_true (List.all_eq_true.mp supported.2 s W.active)
  let g:=s.groups.getD j.val 10
  have ids : (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner g).val=22+g:=by dsimp [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner];have bound: g<10:=(ok j).1;omega
  have sh : ∀ j:S,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell j.val=center (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j) ∧ DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell (j.val+1)=center (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1)):=by decide
  have own : point C t s (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner g)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.pose C t) j:=by
    have small:g<10:=(ok j).1
    rw [point,ite_eq_left (by omega),ids,show 22+g-22=g by omega]
    exact W.owners _ _ (ok j).2
  have stored : W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner g)=coord b d (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.pose C t) j) := by
    rw [W.site (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner g) (by omega),own]
  simp only [localSide,lift3,sso,(sh j).1,(sh j).2,center_stored W,g,stored]

def charge {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover} {t : Ticket} {x y b s}
    (W : Contacts C t x y b s) (j:F) := eval W.centers (faceTerms t s j)

theorem inside_price {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover} {t : Ticket} {x y b s}
    (W : Contacts C t x y b s) (original : Drawn C t x y) (T:DiskCovering.N29.Lower.Classification.Orientation D.labels)
    (O : Oriented C t T b) (j:V) :
    charge W (Fin.castAdd 10 j)=area T d (verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C j)):=by
  have stored (i:V) : W.centers (center (inverse t.pose i))=coord b d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C i):=by
    rw [center_stored];exact congrArg (fun u=>coord b d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u)) (finite.1 _ _)
  have jcast : ∀ j : V,(Fin.castAdd 10 j).val<12 ∧ ((Fin.castAdd 10 j).val:V)=j:=by decide
  rw [charge,faceTerms,evaluate,cell,ite_eq_left (jcast j).1,(jcast j).2,localCore,original.key]
  cases mode:t.reflected <;>
    simpa only [localCore,switch,mode,Bool.false_eq_true,ite_true,ite_false,lift3,value,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central,stored] using O.core j

theorem outside_price {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover} {t : Ticket} {x y b s}
    (W : Contacts C t x y b s) (T:DiskCovering.N29.Lower.Classification.Orientation D.labels) (O : Oriented C t T b) (j:S) :
    charge W (Fin.natAdd 12 j)=area T d (verts (sso C t j)):=by
  have index : ∀ j:S,¬(Fin.natAdd 12 j).val<12 ∧ ((Fin.natAdd 12 j).val-12:S)=j:=by decide
  rw [charge,faceTerms,evaluate,cell,ite_eq_right (index j).1,(index j).2]
  change value id (lift3 W.centers (localSide s j))=_
  rw [side_stored];exact O.outside j

theorem totals {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover} {t : Ticket} {x y b s}
    (W : Contacts C t x y b s) (original:Drawn C t x y) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (hn:n=29) (full:Q=Finset.univ\positiveOwners d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (T:DiskCovering.N29.Lower.Classification.Orientation D.labels)
    (pos:∀f,0<tripleArea d (T.val f)) (O : Oriented C t T b) (ec:(origins D hb).card=2) :
    (∀ j:F,charge W j≤(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ)) ∧ (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.budget:ℝ)<∑ j:F,charge W j:=by
  constructor
  · intro j
    refine Fin.addCases (m:=12) (n:=10) (fun i=>?_) (fun i=>?_) j
    · rw [inside_price W original T O];exact area_cap C M cap T (Finset.mem_filter.mp (central_real C i)).1
    · rw [outside_price W T O];exact area_cap C M cap T (real_sso C t i)
  · rw [Fin.sum_univ_add (a:=12) (b:=10)]
    simp_rw [inside_price W original T O,outside_price W T O]
    exact angle_sum C t A M hn full coarse cap T pos ec
end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame
