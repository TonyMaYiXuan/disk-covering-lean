module

public import DiskCovering.N29.Lower.Residual.Bridge.LeafTariff

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open Geometry.Basic (cross)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Classification.OriginalArea Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Nine.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.Patches
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}

theorem central_identity (R : Physical D x g) (T : Remaining D Q hb x) (f : Bool) (ok : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (hu : r≤(Root.cap:ℝ)) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : P.size=9) (Y : Orientation D.labels) (pos : ∀ f,0<tripleArea d (Y.val f)) :
    |DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.centralPoly R f|=∑ t∈onBlock D.labels.1 Q,raw Y d t := by
  have sz : (Classification.Eighteen.shell Q (positiveOwners d) D.labels.1).card=9 := P.size_eq.symm.trans hs
  obtain ⟨v,o,a,L,_,_,_,stokes⟩ := original_cycle_with_geometry A hu (by have h := T.eleven; omega) sz
    (fun _ _ => True) (fun _ c _ v _ => Classification.BlockStokes.Identity Y Q c v) (fun v _ => Classification.BlockStokes.closed Y Q v)
    (fun C x P ha _ hF hQ _ _ => ⟨trivial,hQ ▸ Classification.BlockStokes.sample ha.normalized x P Y hF⟩)
  obtain ⟨b,u,spun⟩ := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.aligned R T f ok A P hs L
  let s := fun j => d (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.inside R f j)
  let e := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.perm b u
  have same : (fun j => d (v j))=s∘e := funext (fun j => congrArg d (spun j))
  have st : ∀ j,closeStep (e j) (e (j+1)) := (by decide : ∀ (b : Bool) (u j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S),closeStep (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.spin b u j) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.spin b u (j+1))) b u
  have flip := flux_relabel e st s
  rw [←same] at flip
  have axis (p q : Point) : flow (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f p) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f q)=
      (if f then -1 else 1:ℝ)*flow p q := by cases f <;> dsimp [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,DiskCovering.N29.Lower.Residual.Receiver.mirror,Geometry.Circle.mirror,flow,cross] <;> ring
  have eq : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.centralPoly R f=(if f then -1 else 1:ℝ)*flux9 s := by
    simp only [s,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.centralPoly,flux9,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.centerSite,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.inside,axis,←Finset.mul_sum]
  let F := onBlock D.labels.1 Q
  have nn (t : Finset (Fin n)) (h : t∈F) : 0≤raw Y d t := by
    rw [raw,dite_eq_left (Finset.mem_filter.mp h).1];exact div_nonneg (pos _).le (by norm_num)
  have twice (t : Finset (Fin n)) (h : t∈F) : Classification.BlockStokes.mass Y d t=2*raw Y d t := by
    have actual : t∈D.labels.1 := (Finset.mem_filter.mp h).1
    rw [Classification.BlockStokes.mass,raw,dite_eq_left actual,dite_eq_left actual,abs_of_pos (pos _)]
    ring
  have sum : (∑ t∈F,Classification.BlockStokes.mass Y d t)=2*∑ t∈F,raw Y d t := by
    rw [Finset.mul_sum];exact Finset.sum_congr rfl twice
  change (∑ j,cross (d (v j)) (d (v (finRotate 9 j)) ))=∑ t∈F,Classification.BlockStokes.mass Y d t at stokes
  rw [sum] at stokes
  have flux : flux9 (fun j => d (v j))=∑ t∈F,raw Y d t := by
    simp only [(by decide : ∀ j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S,finRotate 9 j=j+1)] at stokes
    unfold flux9 flow;rw [←Finset.sum_div];linarith only [stokes]
  rw [eq,abs_mul,show |(if f then -1 else 1:ℝ)|=1 by cases f <;> norm_num,one_mul,←flip,flux,
    abs_of_nonneg (Finset.sum_nonneg nn)]

theorem central_wallet (R : Physical D x g) (T : Remaining D Q hb x) (f : Bool) (ok : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.centralPoly R f≤(central:ℝ)*r^2 := by
  obtain ⟨Y,pos⟩ := D.incidences.recurs.original_orientation M
  have eq := central_identity R T f ok A hu hn P hs Y pos
  have sz : (onBlock D.labels.1 Q).card=11 := by have num := P.face_count;have := T.eleven;omega
  have cap := Finset.sum_le_sum (s:=onBlock D.labels.1 Q) (fun t h => raw_cap Y M.covering (Finset.mem_filter.mp h).1)
  rw [Finset.sum_const,sz,nsmul_eq_mul] at cap
  apply ((le_abs_self _).trans_eq eq).trans
  norm_num [central,faceCap,areaCap] at cap ⊢
  nlinarith only [cap]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
