module

public import DiskCovering.N29.Lower.B16.Sole.UniformFan

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (Rotation length vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {m n : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

theorem from_curves (bank : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.Remaining) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x) :
    RemainingMass W x := by
  intro j _ c _ _ _ mem
  obtain ⟨depth,ok⟩:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.checked bank .shell c
  simpa only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Nat.cast_one] using
    DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.physical (unitCenter d r x) (shellPoint W j) (by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E] using C.inside)
      .shell c depth ok mem

/-- Apply the one radial-strip certificate with its fixed multipliers to
both actual endpoints and all intervening owners of the very same fan. -/
theorem from_uniform (bank : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.Remaining) (source : Uniform)
    (A : Full D Q v o) (M : CappedMinimum 29 n r d) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    {x : Fin n} (C : Circle D Q x) (z : Fin 248) (address : «matches» (keys.get z).1 W x)
    (adv : ∀ j,W.g j≤3) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    Rest W x (prices.get (keys.get z).2) := by
  intro j hp outside
  let k:=(keys.get z).2
  let p:=prices.get k
  let g : Fin 4:=⟨W.g j,by have:=adv j;omega⟩
  have gn : g≠0:=by intro e;have val:=congrArg Fin.val e;change W.g j=0 at val;omega
  have matchg : 0<(keys.get z).1.advances.get g:=by
    rw [←address.2.1];exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have active:=((aggregate z).1.2 g gn matchg)
  let s:=length (shellPoint W j)
  have lo:=(radial W C A j 0).1
  have hi:=unit_bound M (label W j) coarse
  have sp : 0<s:=lt_of_lt_of_le (by norm_num [q] : (0:ℝ)<q-3) lo
  obtain ⟨lam,nu,mid,lp,np,middle,endpoint⟩:=source g gn s lo (hi.1.trans hi.2) outside
  have markFee:=marked_price bank W A C k j hp
  intro rot aligned
  let Y:=fun t=>rot.apply (ownerPoint W j t)
  have length_eq (t : ℕ) : length (Y t)=length (ownerPoint W j t):=by simp only [Y,length,Geometry.Basic.Rotation.sqNorm_apply]
  have dist_eq (t : ℕ) : length (vsub (Y t) (s,0))=length (vsub (ownerPoint W j t) (shellPoint W j)):=by
    have eq : vsub (Y t) (s,0)=rot.apply (vsub (ownerPoint W j t) (shellPoint W j)):=by
      rw [←aligned];ext <;> dsimp [Y,Geometry.Basic.Rotation.apply,vsub] <;> ring
    rw [eq];simp only [length,Geometry.Basic.Rotation.sqNorm_apply]
  have radii (t : ℕ) (live : t≤W.g j) : allowedRadii s (1/r) (length (Y t)) (length (vsub (Y t) (s,0))):=by
    rw [length_eq,dist_eq];exact all_radii A M W C coarse cap j t live
  refine ⟨lam,nu,mid,lp,np,?_,?_⟩
  · intro t _ lt;exact middle _ _ _ (radii t lt.le)
  intro t ending
  have live : t≤W.g j:=by rcases ending with h|h <;> omega
  have radial:=radii t live
  obtain ⟨a,b,scalar,value⟩:=scalar_of_point sp radial.2.1 radial.2.2.2.2.2.2
  let port:=atEnd W j t
  have usedPort : used W.g port:=by
    rcases ending with first|last
    · simpa [port,atEnd,first] using start_used W.g W.sum j
    · simpa [port,atEnd,last,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt] using end_used W.g j
  have id : unitCenter d r (provider W port)=ownerPoint W j t := by
    simp only [provider,port,atEnd,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start,ownerPoint,who,Nat.cast_add]
  obtain ⟨i,slot,fee⟩:=receiver_price bank W C z address port usedPort
  rw [id,←length_eq] at fee
  have pay:=endpoint _ _ _ a b radial scalar k active i slot
  have val:=value lam nu
  have read : readFee p.positive 0 (W.g j)=(price (p.positive.get g):ℝ):=read_eq _ 0 g
  change 2*(|offset s lam nu (Y t)|+angles (1/r) s lam nu (Y t))+2*((W.g j-1:ℕ):ℝ)*mid+
    shellMass W x p j-tag W x p j+receipt W x p port≤_
  rw [val,read];unfold angles
  change shellMass W x p j-tag W x p j≤markedBill p s at markFee
  change receipt W x p port≤receiverBill p i (length (Y t)) at fee
  change 2*(|endpointValue lam nu s (length (Y t)) a b|+lam*beta (1/r) (length (Y t))+nu*alpha (length (vsub (Y t) (s,0))))+
    2*((W.g j-1:ℕ):ℝ)*mid+markedBill p s+receiverBill p i (length (Y t))≤(price (p.positive.get g):ℝ) at pay
  linarith only [pay,fee,markFee]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
