module

public import DiskCovering.N29.Lower.B15.Four.CrossedRing
public import DiskCovering.N29.Lower.B17.K10.Zero.OuterExit
public import DiskCovering.N29.Lower.Classification.AnnularCrossedAffine
meta import DiskCovering.N29.Lower.B15.Four.CrossedRing
meta import DiskCovering.N29.Lower.B17.K10.Zero.OuterExit
meta import DiskCovering.N29.Lower.Classification.AnnularCrossedAffine

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed
def rate : ℚ:=237/10
def ceiling : ℚ:=14541/1000
def mean : ℚ:=2891/500
def fuel : Nat:=14
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed
open DiskCovering.N29.Lower.Classification (CappedMinimum Listed PairLabels PhysicalDiagram Rim StrictArcFamily TurnBox cover_radius_pos cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength («prefix»)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OwnerAnnulus
open scoped Classical BigOperators
noncomputable section
abbrev Shell:=Central.Classification.SeventeenCentral.Annular.ShellSlot
abbrev Index:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id

theorem scalar_price : B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.priceRun rate ceiling 0 1 fuel=true:=by native_decide

def support (g : Shell→Nat) (j : Slot) : Shell:=
  ((List.finRange 10).find? (fun t=>decide (j∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.band g t))).getD 0

theorem supports (g : Shell→Nat) (full : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g 10=17) (j : Slot) : j∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.band g (support g j) :=by
  have ex:∃ k : Nat,k≤10 ∧ j.val<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g k:=⟨10,le_rfl,by rw [full];exact j.isLt⟩
  let k:=Nat.find ex;have found:=Nat.find_spec ex
  change k≤10 ∧ j.val<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g k at found
  have pos:0<k:=by by_contra! no;rw [show k=0 by omega] at found;simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix] at found
  let t : Shell:=⟨k-1,by omega⟩
  have lo:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g t.val≤j.val:=by
    by_contra! lt;exact Nat.find_min ex (show t.val<k by dsimp [t];omega) ⟨by dsimp [t];omega,lt⟩
  have right:j.val<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g (t.val+1):=by rw [show t.val+1=k by dsimp [t];omega];exact found.2
  have live:j∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.band g t:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo,right⟩
  let inBand : Shell → Bool := fun t => decide (j ∈ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.band g t)
  change j ∈ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.band g (((List.finRange 10).find? inBand).getD 0)
  cases id : (List.finRange 10).find? inBand with
  | none =>
    have bad := List.find?_eq_none.mp id t (List.mem_finRange _)
    simp [inBand,live] at bad
  | some a =>
    have good : inBand a = true := List.find?_some (p := inBand) id
    exact of_decide_eq_true (show decide (j ∈ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.band g a) = true from good)

variable {g : Shell → Nat} {r : ℝ}

def leg (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : Slot) :=sqDist (P.points i.val) (P.sites (Central.Classification.SeventeenCentral.Annular.sh (support g i)))
def sideSq (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : Slot) :=sqDist (P.sites (Central.Classification.SeventeenCentral.Annular.o i)) (P.sites (Central.Classification.SeventeenCentral.Annular.o (i+1)))
def angleAt (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : Slot) :=angle (P.sites (Central.Classification.SeventeenCentral.Annular.o i)) (P.sites (Central.Classification.SeventeenCentral.Annular.o (i+1)))
def charge (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : Slot) :=
  DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (P.points i.val) (P.sites (Central.Classification.SeventeenCentral.Annular.sh (support g i))) (P.sites (Central.Classification.SeventeenCentral.Annular.o i)) (P.sites (Central.Classification.SeventeenCentral.Annular.o (i+1)))+
    (49/10)*sqDist (P.points i.val) (P.sites (Central.Classification.SeventeenCentral.Annular.o i))
structure Paid (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) : Prop where
  average : (∑ i,leg P i)<17*(mean:ℝ)*r^2
  side_cost : ∀ i,∀ h : ℝ,0<h → leg P i+(1+1/(2*h))*sideSq P i≤(5+2*h+2/h)*r^2
  affine_cost : ∀ i,charge P i≤(59/10)*r^2

theorem circle {n : ℕ} {e : Fin n→Point} {mark : Fin n→Rim} (H : PhysicalDiagram e mark r)
    (M : CappedMinimum 29 n r e) {o : Slot→Fin n} (source : Listed (positiveOwners e) H.labels.2 o) :
    2*Real.pi≤∑ i,angle (e (o i)) (e (o (cycleNext i))) :=by
  have sum {b : Nat} (s : Fin b→Fin n) (valid : Listed (positiveOwners e) H.labels.2 s) :
      (∑ i,angle (e (s i)) (e (s (cycleNext i))))=∑ q∈H.labels.2,angle (e q.1) (e q.2):=by
    rw [←valid.2.2,PairLabels,Finset.sum_image]
    intro i _ j _ eq;exact valid.1 (congrArg Prod.fst eq)
  have h:(positiveOwners e).card=17:=by rw [←source.2.1,Finset.card_image_of_injective _ source.1];decide
  have turn:=DiskCovering.N29.Lower.Classification.AnnularPrice.owner_turns H M (by omega)
  simp only [DiskCovering.N29.Lower.Classification.OriginalArea.p,Geometry.Basic.OrthogonalPhase.scale_angle (show 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q])] at turn
  rw [sum o source,←sum H.owner H.listed];exact turn

theorem edge_price {n : ℕ} {e : Fin n→Point} {mark : Fin n→Rim} {H : PhysicalDiagram e mark r}
    (M : CappedMinimum 29 n r e) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    {o : Slot→Fin n} {t : TurnBox 17} (listed : Listed (positiveOwners e) H.labels.2 o) (family : StrictArcFamily o e t)
    (j : Slot) (s : Fin n) (actual : ({o j,o (j+1),s}:Finset (Fin n))∈H.labels.1) :
    let A:=e (o j);let B:=e (o (j+1));let X:=e s;let S:=switchPoint t j
    (1/r)^2*sqDist S X+(rate:ℝ)*angle A B<(ceiling:ℝ) ∧
    (∀ h : ℝ,0<h → sqDist S X+(1+1/(2*h))*sqDist A B≤(5+2*h+2/h)*r^2) ∧
    DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine S X A B+(49/10)*sqDist S A≤(59/10)*r^2 :=by
  let i:=o j;let k:=o (j+1);let F : Finset (Fin n):={i,k,s}
  have card:F.card=3:=(H.incidences.faces _ actual).1
  have ik:i≠k:=listed.1.ne ((by decide : ∀ j : Slot,j≠j+1) j)
  have isite:i≠s:=by
    intro eq
    have id:F={i,k}:=by ext x;simp [F,←eq,or_comm]
    rw [id,Finset.card_pair ik] at card;omega
  have ksite:k≠s:=by
    intro eq
    have id:F={i,k}:=by ext x;simp [F,←eq]
    rw [id,Finset.card_pair ik] at card;omega
  obtain ⟨T,pos⟩:=H.incidences.recurs.original_orientation M
  have signed:=rim_raw T ik isite ksite (listed.2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) actual
  have realFace : F ∈ H.labels.1 := actual
  change DiskCovering.N29.Lower.Classification.OriginalArea.raw T e F = orient (e i) (e k) (e s) / 2 at signed
  rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left realFace] at signed
  have inward:0≤orient (e i) (e k) (e s):=by linarith only [signed,pos ⟨F,actual⟩]
  obtain ⟨unit,tie,hit⟩:=family.closed_arcs.switch_incidence M.covering j
  obtain ⟨w,_,legs⟩:=H.face_rods M.covering actual
  have mA:i∈F:=by simp [F]
  have mB:k∈F:=by simp [F]
  have mS:s∈F:=by simp [F]
  have hA:=legs i mA;have hB:=legs k mB;have hS:=legs s mS
  have x:=DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.switch_sign M family ik
  have next : cycleNext j = j + 1 := rfl
  rw [next] at tie x
  have rpos:=cover_radius_pos M.covering
  have ha:= (sqDist_swap (e i) (switchPoint t j)).trans_le hit
  have hb:= (sqDist_swap (e k) (switchPoint t j)).trans_le (tie.symm.trans_le hit)
  refine ⟨B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.original_at rate ceiling (by norm_num [rate]) fuel scalar_price rpos cap unit ha hb hA.1 hB.1 hS.1,
    B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.tariff rpos.le ha hb hA.1 hB.1 hS.1,?_⟩
  have fee:=DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.face rpos (by norm_num : (3:ℝ)≤49/10) (by linarith only [coarse] : 1≤49/10*r)
    unit tie hit (show sqDist w (e i)=sqDist w (e k) by exact le_antisymm (hA.2 _) (hB.2 _))
    (show sqDist w (e i)=sqDist w (e s) by exact le_antisymm (hA.2 _) (hS.2 _))
    ((sqDist_swap w _).trans_le hA.1) (M.radial_wall i) (M.radial_wall k) x inward
  linarith only [fee]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed
open DiskCovering.N29.Lower.Classification (CappedMinimum Listed PhysicalDiagram Rim cover_radius_pos cycleNext positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength («prefix»)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OwnerAnnulus
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem paid (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (zero : origins D hb=∅) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (p : Central.Classification.SeventeenCentral.Catalog.Pose) :
    ∃ P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r,Paid P ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p P :=by
  let V:=C.cumulative;let b:=backwards V.flip p;let e:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d;let label:=indexAt C p
  let o:=rimOrder label;let g:=width V p
  obtain ⟨H,faces,border⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.actual_diagram D M cap b
  obtain ⟨P,t,stored,arcs,site,point⟩:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.realization C zero M cap p
  have L : CappedMinimum 29 n r e := by
    cases h : b with
    | false => simpa only [e, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers, h, Bool.false_eq_true, ite_false] using M
    | true => simpa only [e, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers, h, ite_true] using DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  have listed:Listed (positiveOwners e) H.labels.2 o:=border.symm ▸ stored
  have same (j : Slot) : label (Central.Classification.SeventeenCentral.Annular.o j)=o j:=by congr 1;exact (by decide : ∀ j : Slot,Central.Classification.SeventeenCentral.Annular.o j=B17Unit22.SwitchMatrix.site j.val) j
  have siteEq (j : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Site) : P.sites j = e (label j) := site j
  have next (j : Slot) : cycleNext j = j + 1 := rfl
  have turns : 2 * Real.pi ≤ ∑ i, angleAt P i := by
    simpa only [angleAt, siteEq, same, next] using circle H L listed
  have hfull:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g 10=17:=(full_turn V p zero).2
  have price (i : Slot) : (1/r)^2*leg P i+(rate:ℝ)*angleAt P i<(ceiling:ℝ) ∧
      (∀ h : ℝ,0<h → leg P i+(1+1/(2*h))*sideSq P i≤(5+2*h+2/h)*r^2) ∧ charge P i≤(59/10)*r^2:=by
    let s:=support g i;let z:=label (Central.Classification.SeventeenCentral.Annular.sh s)
    obtain ⟨lhs,rhs⟩:=(Finset.mem_filter.mp (supports g hfull i)).2
    have real:({o i,o (i+1),z}:Finset (Fin n))∈H.labels.1:=by
      rw [faces];simpa only [z,←same] using outer_at_pose C p zero i s lhs rhs
    have guards:=edge_price L coarse cap listed arcs i z real
    simpa only [leg,sideSq,angleAt,charge,siteEq,same,point,z,s,g,V] using guards
  refine ⟨P,⟨?_,fun i=>(price i).2.1,fun i=>(price i).2.2⟩,⟨t,stored,arcs,site,point⟩⟩
  have sum:=Finset.sum_lt_sum (s:=Finset.univ) (fun i _=>(price i).1.le)
    (show ∃ i∈(Finset.univ : Finset Slot),(1/r)^2*leg P i+(rate:ℝ)*angleAt P i<(ceiling:ℝ) from ⟨0,Finset.mem_univ _,(price 0).1⟩)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum
  have coeff:(1/r)^2*(∑ i,leg P i)<17*(mean:ℝ):=by norm_num [rate,mean,ceiling] at sum ⊢;linarith only [sum,turns,Real.pi_gt_d4]
  have rp:=cover_radius_pos M.covering
  have out:=mul_lt_mul_of_pos_right coeff (sq_pos_of_pos rp)
  rwa [mul_right_comm ((1/r)^2) _ (r^2),show (1/r)^2*r^2=1 by field_simp [rp.ne'],one_mul] at out

structure Supplied (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.Required D Q hb cover where
  original_charges : (origins D hb).card=0 →
    let C := toRequired.toCoordinates
    ∃ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,∃ s b,
      width C.cumulative p=digit (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.exteriorCode i) ∧ (∀ j,width C.cumulative C.pose j=digit (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.exteriorCode i) (perm s b j)) ∧
      DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.dispatch C i ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i≤1→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.fixed i=false) ∧ ∃ U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r,Paid U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U

theorem original_charges (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.Required D Q hb cover)) : Nonempty (Supplied D Q hb cover) :=by
  obtain ⟨R⟩:=stock;refine ⟨⟨R,?_⟩⟩;intro none
  let C := R.toCoordinates
  obtain ⟨i,p,s,b,c,w,src,prior⟩:=R.original_cost none
  refine ⟨i,p,s,b,c,w,src,prior,?_⟩
  exact paid C (Finset.card_eq_zero.mp none) M coarse cap p
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength («prefix» raw)
open Geometry.Basic (cross)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open scoped Classical BigOperators Fin.NatCast
noncomputable section
abbrev Shell:=Central.Classification.SeventeenCentral.Annular.ShellSlot
def area {m : Nat} [NeZero m] (v : Fin m→Point) := (∑ j,cross (v j) (v (j+1)))/2
variable {g : Shell → Nat} {r : ℝ}

def owner (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : Slot) :=P.sites (Central.Classification.SeventeenCentral.Annular.o i)
def shellPoint (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : Shell) :=P.sites (Central.Classification.SeventeenCentral.Annular.sh i)
def top : ℚ:=12990381057/10^10
theorem sharp : (ownerFaceArea:ℝ)≤(top:ℝ):=by norm_num [ownerFaceArea,top]

theorem face (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (a b c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Site)
    (m : ({a,b,c}:Finset DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Site)∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g) : twice (P.sites a) (P.sites b) (P.sites c)≤2*(top:ℝ)*r^2:=by
  obtain ⟨w,_,legs,_⟩:=P.witnesses _ m
  have bill:=triangle_budget w (P.sites a) (P.sites b) (P.sites c) (legs _ (by simp)) (legs _ (by simp)) (legs _ (by simp))
  nlinarith only [bill,mul_le_mul_of_nonneg_right sharp (sq_nonneg r)]

theorem glue (g : Shell→Nat) (v : Nat→ℝ) (k : Nat) :
    (∑ j∈Finset.range k,∑ i∈Finset.range (g (j:Shell)),v (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g j+i))=∑ i∈Finset.range (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g k),v i :=by
  induction k with
  | zero=>simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix]
  | succ k ih=>
    have step:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g (k+1)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g k+g (k:Shell):=Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ,ih,step,Finset.sum_range_add]

theorem shells (g : Shell→Nat) (last : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g 10=17) (t : Shell) :
    (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g (t.val+1):Slot)=(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g (t+1).val:Slot):=by
  by_cases f:t.val=9
  · have h:(t+1).val=0:=(by decide : ∀ t : Shell,t.val=9→(t+1).val=0) t f
    rw [f,h];change (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g 10:Slot)=(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g 0:Slot);rw [last];simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix]
  · exact congrArg (fun k : Nat=>(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g k:Slot)) ((by decide : ∀ t : Shell,t.val≠9→t.val+1=(t+1).val) t f)

open scoped Fin.CommRing in
theorem balance (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (last : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g 10=17) :
    area (owner P)-area (shellPoint P)≤27*(top:ℝ)*r^2 :=by
  let O:=owner P;let S:=shellPoint P
  let K:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g
  let start:=fun t : Shell=>(K t.val:Slot)
  let endAt:=fun t : Shell=>(K (t.val+1):Slot)
  let X:=fun t : Shell=>∑ i∈Finset.range (g t),twice (S t) (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1))
  let Y:=fun t : Shell=>twice (S (t+1)) (S t) (O (endAt t))
  have nxt (t : Shell) : K (t.val+1)=K t.val+g t:=by simp only [K,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix,Finset.sum_range_succ,Fin.cast_val_eq_self]
  have raw (t : Shell) : X t=(∑ i∈Finset.range (g t),cross (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1)))+
      cross (S t) (O (start t))-cross (S t) (O (endAt t)):=by
    have telescope (k : Nat) : (∑ i∈Finset.range k,twice (S t) (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1)))=
        (∑ i∈Finset.range k,cross (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1)))+
        cross (S t) (O ((K t.val):Slot))-cross (S t) (O ((K t.val+k:Nat):Slot)):=by
      induction k with
      | zero=>simp
      | succ k ih=>
        have next : ((K t.val + k.succ : Nat) : Slot) = ((K t.val + k : Nat) : Slot) + 1 := by
          rw [Nat.add_succ, Nat.cast_succ]
        simp only [Finset.sum_range_succ]
        rw [ih]
        simp only [twice, next]
        dsimp only [cross]
        ring
    simpa only [X,start,endAt,nxt] using telescope (g t)
  have seam (t : Shell) : X t+Y t=(∑ i∈Finset.range (g t),cross (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1)))-
      cross (S t) (S (t+1))+cross (S t) (O (start t))-cross (S (t+1)) (O (start (t+1))):=by
    rw [raw];dsimp only [Y,twice];rw [show endAt t=start (t+1) from shells g last t];dsimp [cross];ring
  have circles : (∑ t : Shell,∑ i∈Finset.range (g t),cross (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1)))=
      ∑ i : Slot,cross (O i) (O (i+1)) :=by
    let f:=fun i : Nat=>cross (O (i:Slot)) (O ((i:Slot)+1))
    have h:=glue g f 10;rw [last] at h
    rw [←Fin.sum_univ_eq_sum_range (fun j : Nat=>∑ i∈Finset.range (g (j:Shell)),f (K j+i)) 10,
        ←Fin.sum_univ_eq_sum_range f 17] at h
    simpa only [K,f,Fin.cast_val_eq_self] using h
  have cancel : (∑ t : Shell,cross (S (t+1)) (O (start (t+1))))=∑ t : Shell,cross (S t) (O (start t)):=
    Equiv.sum_comp (Equiv.addRight (1:Shell)) (fun t=>cross (S t) (O (start t)))
  have net : (∑ t, (X t+Y t))=2*(area O-area S):=by
    simp_rw [seam];rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,circles,cancel]
    unfold area;ring
  let C:=(2:ℝ)*(top:ℝ)*r^2
  have payX (t : Shell) : X t≤(g t:ℝ)*C:=by
    apply (Finset.sum_le_sum (s:=Finset.range (g t)) (g:=fun _=>C) (fun off h=>?_)).trans_eq (by simp)
    have h' : K t.val+off<K (t.val+1):=by rw [nxt];have small:=Finset.mem_range.mp h;omega
    have mono:Monotone K:=by apply monotone_nat_of_le_succ;intro i;dsimp only [K,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix];rw [Finset.sum_range_succ];omega
    have up:=mono (show t.val+1≤10 by have a:=t.isLt;omega)
    rw [show K 10=17 from last] at up
    let i : Slot := ((K t.val + off : Nat) : Slot)
    have val:i.val=K t.val+off:=by change (K t.val+off)%17=_;exact Nat.mod_eq_of_lt (by omega)
    have band:i∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.band g t:=by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change K t.val ≤ i.val ∧ i.val < K (t.val + 1)
      rw [val]
      exact ⟨Nat.le_add_right _ _, h'⟩
    have actual : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os t i∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g:=Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,Finset.mem_image.mpr ⟨i,band,rfl⟩⟩)
    apply face P (Central.Classification.SeventeenCentral.Annular.sh t) (Central.Classification.SeventeenCentral.Annular.o i) (Central.Classification.SeventeenCentral.Annular.o (i+1))
    have id : ({Central.Classification.SeventeenCentral.Annular.sh t,Central.Classification.SeventeenCentral.Annular.o i,Central.Classification.SeventeenCentral.Annular.o (i+1)}:Finset DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Site)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os t i:=by ext x;simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os,or_comm,or_left_comm]
    rw [id];exact actual
  have payY (t : Shell) : Y t≤C:=by
    apply face P (Central.Classification.SeventeenCentral.Annular.sh (t+1)) (Central.Classification.SeventeenCentral.Annular.sh t) (Central.Classification.SeventeenCentral.Annular.o (endAt t))
    have actual:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.ss g t∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g:=Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    have id : ({Central.Classification.SeventeenCentral.Annular.sh (t+1),Central.Classification.SeventeenCentral.Annular.sh t,Central.Classification.SeventeenCentral.Annular.o (endAt t)}:Finset DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Site)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.ss g t:=by ext x;simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.ss,endAt,K,or_left_comm]
    rw [id];exact actual
  have pay:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>add_le_add (payX t) (payY t))
  have count:(∑ t,g t)=17:=by
    unfold DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix at last
    rw [←Fin.sum_univ_eq_sum_range (fun j : Nat=>g (j:Shell)) 10] at last
    simpa only [Fin.cast_val_eq_self] using last
  rw [net,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at pay
  have ct:(∑ t : Shell,(g t:ℝ))=17:=by exact_mod_cast count
  rw [ct] at pay;dsimp only [C] at pay
  norm_num at pay;linarith only [pay]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea
def oriented : Array Nat:=#[0xba7b76ab5b65a535439807a0870a30320210,0xba6a76b65ab3b535439807a0870a30320210,0xba7b76b65ab3b535439807a0870a30320210,0xba7b76ab4b64654a439807a0870a30320210,0xba7b76ab5b65a54a439807a0870a30320210,0xba6a76b65ab4b54a439807a0870a30320210,0xba7b76b65ab4b54a439807a0870a30320210,0xba7b76b64654ab3b439807a0870a30320210,0xba7b76b65b54ab3b439807a0870a30320210,0xab6b76a65a53543ba09807b0870a30320210,0xb76ab5b65a53543ba09807b0870a30320210,0xab6b76a64654a43ba09807b0870a30320210,0xab6b76a65a54a43ba09807b0870a30320210,0xb76ab5b65a54a43ba09807b0870a30320210,0xba7987b76ab5b65a535437a0970a30320210,0x987ba6a76b65ab3b535437a0970a30320210,0xba7987b76b65ab3b535437a0970a30320210,0xba7987b76ab4b64654a437a0970a30320210,0xba7987b76ab5b65a54a437a0970a30320210,0xba7987b75765ab4b54a437a0970a30320210,0x987ba6a76b65ab4b54a437a0970a30320210,0xba7987b76b65ab4b54a437a0970a30320210,0x987ba6a76b64654ab3b437a0970a30320210,0xba7987b76b64654ab3b437a0970a30320210,0x987ba5a75765b54ab3b437a0970a30320210,0xba7987b75765b54ab3b437a0970a30320210,0x987a76ba5a65b54ab3b437a0970a30320210,0x987ba6a76b65b54ab3b437a0970a30320210,0xba7987b76b65b54ab3b437a0970a30320210,0x987ab6b76a65a53543ba07b0970a30320210,0x987b76ab5b65a53543ba07b0970a30320210,0x987ab6b76a64654a43ba07b0970a30320210,0x987b76ab4b64654a43ba07b0970a30320210,0x987ab5b75765a54a43ba07b0970a30320210,0x987ab6b76a65a54a43ba07b0970a30320210,0x987b76ab5b65a54a43ba07b0970a30320210,0x987b75765ab4b54a43ba07b0970a30320210,0x987b76b65ab4b54a43ba07b0970a30320210,0xb98b87a76a65a535439b0b707a0a30320210,0xb98b87a76a64654a439b0b707a0a30320210,0xb98b87a75765a54a439b0b707a0a30320210,0xb98b87a76a65a54a439b0b707a0a30320210,0xba8b87ab5b75765a535438a0980a30320210,0xba8b87ab6b76a65a535438a0980a30320210,0xba8b86876ab5b65a535438a0980a30320210,0xba7a87b76ab5b65a535438a0980a30320210,0xba8b87b76ab5b65a535438a0980a30320210,0xba7a87b75765ab3b535438a0980a30320210,0xba8b87b75765ab3b535438a0980a30320210,0xba6a86876b65ab3b535438a0980a30320210,0xba8b86876b65ab3b535438a0980a30320210,0xa87ba6a76b65ab3b535438a0980a30320210,0xba7a87b76b65ab3b535438a0980a30320210,0xba8b87b76b65ab3b535438a0980a30320210,0xba8b87ab6b76654a636438a0980a30320210,0xba7a87b76654ab3b636438a0980a30320210,0xba8b87b76654ab3b636438a0980a30320210,0xba8b87ab4b74764654a438a0980a30320210,0xba8b87ab6b76a64654a438a0980a30320210,0xba8b86876ab4b64654a438a0980a30320210,0xba7a87b76ab4b64654a438a0980a30320210,0xba8b87b76ab4b64654a438a0980a30320210,0xba8b87765ab4b74754a438a0980a30320210,0xba8b87ab5b75765a54a438a0980a30320210,0xba8b87ab6b76a65a54a438a0980a30320210,0xb87b768b5a85b65a54a438a0980a30320210,0xba8b86876ab5b65a54a438a0980a30320210,0xba7a87b76ab5b65a54a438a0980a30320210,0xba8b87b76ab5b65a54a438a0980a30320210,0xa87b76b657b4a74b54a438a0980a30320210,0xba8b85875765ab4b54a438a0980a30320210,0xba7a87b75765ab4b54a438a0980a30320210,0xba8b87b75765ab4b54a438a0980a30320210,0xba8876b85865ab4b54a438a0980a30320210,0xba6a86876b65ab4b54a438a0980a30320210,0xba8b86876b65ab4b54a438a0980a30320210,0xa87ba6a76b65ab4b54a438a0980a30320210,0xba7a87b76b65ab4b54a438a0980a30320210,0xba8b87b76b65ab4b54a438a0980a30320210,0xa87a76b65b546b3a63b438a0980a30320210,0xba7a87b74764654ab3b438a0980a30320210,0xba8b87b74764654ab3b438a0980a30320210,0xba6a86876b64654ab3b438a0980a30320210,0xba8b86876b64654ab3b438a0980a30320210,0xa87ba6a76b64654ab3b438a0980a30320210,0xba7a87b76b64654ab3b438a0980a30320210,0xba8b87b76b64654ab3b438a0980a30320210,0xba7a87765b74754ab3b438a0980a30320210,0xba8b87765b74754ab3b438a0980a30320210,0xba5a85875765b54ab3b438a0980a30320210,0xba8b85875765b54ab3b438a0980a30320210,0xa87ba5a75765b54ab3b438a0980a30320210,0xba7a87b75765b54ab3b438a0980a30320210,0xba8b87b75765b54ab3b438a0980a30320210,0x876ba5a85865b54ab3b438a0980a30320210,0xba8876b85865b54ab3b438a0980a30320210,0xa86876ba5a65b54ab3b438a0980a30320210,0xa87a76ba5a65b54ab3b438a0980a30320210,0xba6a86876b65b54ab3b438a0980a30320210,0xba8b86876b65b54ab3b438a0980a30320210,0xa87ba6a76b65b54ab3b438a0980a30320210,0xba7a87b76b65b54ab3b438a0980a30320210,0xba8b87b76b65b54ab3b438a0980a30320210,0xab7b87a75765a53543ba08b0980a30320210,0xb87ab5b75765a53543ba08b0980a30320210,0xab6b86876a65a53543ba08b0980a30320210,0xab7b87a76a65a53543ba08b0980a30320210,0xb87ab6b76a65a53543ba08b0980a30320210,0xb86876ab5b65a53543ba08b0980a30320210,0xb87b76ab5b65a53543ba08b0980a30320210,0xab7b87a76654a63643ba08b0980a30320210,0xb87ab6b76654a63643ba08b0980a30320210,0xab7b87a74764654a43ba08b0980a30320210,0xb87ab4b74764654a43ba08b0980a30320210,0xab6b86876a64654a43ba08b0980a30320210,0xab7b87a76a64654a43ba08b0980a30320210,0xb87ab6b76a64654a43ba08b0980a30320210,0xb86876ab4b64654a43ba08b0980a30320210,0xb87b76ab4b64654a43ba08b0980a30320210,0xab7b87765a74754a43ba08b0980a30320210,0xb87765ab4b74754a43ba08b0980a30320210,0xab5b85875765a54a43ba08b0980a30320210,0xab7b87a75765a54a43ba08b0980a30320210,0xb87ab5b75765a54a43ba08b0980a30320210,0xab6b86876a65a54a43ba08b0980a30320210,0xab7b87a76a65a54a43ba08b0980a30320210,0xb87ab6b76a65a54a43ba08b0980a30320210,0xb86876ab5b65a54a43ba08b0980a30320210,0xb87b76ab5b65a54a43ba08b0980a30320210,0xb85875765ab4b54a43ba08b0980a30320210,0xb87b75765ab4b54a43ba08b0980a30320210,0xb86876b65ab4b54a43ba08b0980a30320210,0xb87b76b65ab4b54a43ba08b0980a30320210,0xba9b98ab7b87a75765a535439a0a30320210,0xba9b97987ab5b75765a535439a0a30320210,0xba8a98b87ab5b75765a535439a0a30320210,0xba9b98b87ab5b75765a535439a0a30320210,0xba9b98876ab5b85865a535439a0a30320210,0xba9b98ab6b86876a65a535439a0a30320210,0xba9b98ab7b87a76a65a535439a0a30320210,0xb98b879b6a96b76a65a535439a0a30320210,0xba9b97987ab6b76a65a535439a0a30320210,0xba8a98b87ab6b76a65a535439a0a30320210,0xba9b98b87ab6b76a65a535439a0a30320210,0xa98b87b768b5a85b65a535439a0a30320210,0xba9b96986876ab5b65a535439a0a30320210,0xba8a98b86876ab5b65a535439a0a30320210,0xba9b98b86876ab5b65a535439a0a30320210,0xba9987b96976ab5b65a535439a0a30320210,0xba7a97987b76ab5b65a535439a0a30320210,0xba9b97987b76ab5b65a535439a0a30320210,0xa98ba7a87b76ab5b65a535439a0a30320210,0xba8a98b87b76ab5b65a535439a0a30320210,0xba9b98b87b76ab5b65a535439a0a30320210,0xba7a97987b75765ab3b535439a0a30320210,0xba9b97987b75765ab3b535439a0a30320210,0xa98ba7a87b75765ab3b535439a0a30320210,0xba8a98b87b75765ab3b535439a0a30320210,0xba9b98b87b75765ab3b535439a0a30320210,0xba8a98876b85865ab3b535439a0a30320210,0xba6a96986876b65ab3b535439a0a30320210,0xba9b96986876b65ab3b535439a0a30320210,0xa98ba6a86876b65ab3b535439a0a30320210,0xba8a98b86876b65ab3b535439a0a30320210,0xba9b98b86876b65ab3b535439a0a30320210,0x987ba6a96976b65ab3b535439a0a30320210,0xba9987b96976b65ab3b535439a0a30320210,0xa97987ba6a76b65ab3b535439a0a30320210,0xa98a87ba6a76b65ab3b535439a0a30320210,0xba7a97987b76b65ab3b535439a0a30320210,0xba9b97987b76b65ab3b535439a0a30320210,0xa98ba7a87b76b65ab3b535439a0a30320210,0xba8a98b87b76b65ab3b535439a0a30320210,0xba9b98b87b76b65ab3b535439a0a30320210,0xba9b98ab7b87a76654a636439a0a30320210,0xba9b97987ab6b76654a636439a0a30320210,0xba8a98b87ab6b76654a636439a0a30320210,0xba9b98b87ab6b76654a636439a0a30320210,0xba7a97987b76654ab3b636439a0a30320210,0xa98ba7a87b76654ab3b636439a0a30320210,0xba8a98b87b76654ab3b636439a0a30320210,0xba9b98ab7b87a74764654a439a0a30320210,0xba9b97987ab4b74764654a439a0a30320210,0xba8a98b87ab4b74764654a439a0a30320210,0xba9b98b87ab4b74764654a439a0a30320210,0xba9b98ab6b86876a64654a439a0a30320210,0xba9b98ab7b87a76a64654a439a0a30320210,0xb98b879b6a96b76a64654a439a0a30320210,0xba9b97987ab6b76a64654a439a0a30320210,0xba8a98b87ab6b76a64654a439a0a30320210,0xba9b98b87ab6b76a64654a439a0a30320210,0xba8a98b86876ab4b64654a439a0a30320210,0xba9b98b86876ab4b64654a439a0a30320210,0xba9987b96976ab4b64654a439a0a30320210,0xba7a97987b76ab4b64654a439a0a30320210,0xba9b97987b76ab4b64654a439a0a30320210,0xa98ba7a87b76ab4b64654a439a0a30320210,0xba8a98b87b76ab4b64654a439a0a30320210,0xba9b98b87b76ab4b64654a439a0a30320210,0xba9b98ab7b87765a74754a439a0a30320210,0xba8a98b87765ab4b74754a439a0a30320210,0xba9b98b87765ab4b74754a439a0a30320210,0xba9b98ab5b85875765a54a439a0a30320210,0xba9b98ab7b87a75765a54a439a0a30320210,0xba9b97987ab5b75765a54a439a0a30320210,0xba8a98b87ab5b75765a54a439a0a30320210,0xba9b98b87ab5b75765a54a439a0a30320210,0xba9b98876ab5b85865a54a439a0a30320210,0xba9b98ab6b86876a65a54a439a0a30320210,0xba9b98ab7b87a76a65a54a439a0a30320210,0xb98b879b6a96b76a65a54a439a0a30320210,0xba9b97987ab6b76a65a54a439a0a30320210,0xba8a98b87ab6b76a65a54a439a0a30320210,0xba9b98b87ab6b76a65a54a439a0a30320210,0xa98b87b768b5a85b65a54a439a0a30320210,0xba9b96986876ab5b65a54a439a0a30320210,0xba8a98b86876ab5b65a54a439a0a30320210,0xba9b98b86876ab5b65a54a439a0a30320210,0xba9987b96976ab5b65a54a439a0a30320210,0xba7a97987b76ab5b65a54a439a0a30320210,0xba9b97987b76ab5b65a54a439a0a30320210,0xa98ba7a87b76ab5b65a54a439a0a30320210,0xba8a98b87b76ab5b65a54a439a0a30320210,0xba9b98b87b76ab5b65a54a439a0a30320210,0xa97987b76b657b4a74b54a439a0a30320210,0xa98a87b76b657b4a74b54a439a0a30320210,0xba8a98b85875765ab4b54a439a0a30320210,0xba9b98b85875765ab4b54a439a0a30320210,0xba7a97987b75765ab4b54a439a0a30320210,0xba9b97987b75765ab4b54a439a0a30320210,0xa98ba7a87b75765ab4b54a439a0a30320210,0xba8a98b87b75765ab4b54a439a0a30320210,0xba9b98b87b75765ab4b54a439a0a30320210,0xba8a98876b85865ab4b54a439a0a30320210,0xba9b98876b85865ab4b54a439a0a30320210,0xba6a96986876b65ab4b54a439a0a30320210,0xba9b96986876b65ab4b54a439a0a30320210,0xa98ba6a86876b65ab4b54a439a0a30320210,0xba8a98b86876b65ab4b54a439a0a30320210,0xba9b98b86876b65ab4b54a439a0a30320210,0x987ba6a96976b65ab4b54a439a0a30320210,0xba9987b96976b65ab4b54a439a0a30320210,0xa97987ba6a76b65ab4b54a439a0a30320210,0xa98a87ba6a76b65ab4b54a439a0a30320210,0xba7a97987b76b65ab4b54a439a0a30320210,0xba9b97987b76b65ab4b54a439a0a30320210,0xa98ba7a87b76b65ab4b54a439a0a30320210,0xba8a98b87b76b65ab4b54a439a0a30320210,0xba9b98b87b76b65ab4b54a439a0a30320210,0xa98a86876b65b546b3a63b439a0a30320210,0xa97987a76b65b546b3a63b439a0a30320210,0xa98a87a76b65b546b3a63b439a0a30320210,0xa98ba7a87b74764654ab3b439a0a30320210,0xa98ba6a86876b64654ab3b439a0a30320210,0xba8a98b86876b64654ab3b439a0a30320210,0xba9b98b86876b64654ab3b439a0a30320210,0xba9987b96976b64654ab3b439a0a30320210,0xa97987ba6a76b64654ab3b439a0a30320210,0xa98a87ba6a76b64654ab3b439a0a30320210,0xba7a97987b76b64654ab3b439a0a30320210,0xba9b97987b76b64654ab3b439a0a30320210,0xa98ba7a87b76b64654ab3b439a0a30320210,0xba8a98b87b76b64654ab3b439a0a30320210,0xba9b98b87b76b64654ab3b439a0a30320210,0xa98ba7a87765b74754ab3b439a0a30320210,0xa98ba5a85875765b54ab3b439a0a30320210,0xba8a98b85875765b54ab3b439a0a30320210,0xa97987ba5a75765b54ab3b439a0a30320210,0xa98a87ba5a75765b54ab3b439a0a30320210,0xba7a97987b75765b54ab3b439a0a30320210,0xba9b97987b75765b54ab3b439a0a30320210,0xa98ba7a87b75765b54ab3b439a0a30320210,0xba8a98b87b75765b54ab3b439a0a30320210,0xba9b98b87b75765b54ab3b439a0a30320210,0xa98876ba5a85865b54ab3b439a0a30320210,0xba8a98876b85865b54ab3b439a0a30320210,0xa98a86876ba5a65b54ab3b439a0a30320210,0xa97987a76ba5a65b54ab3b439a0a30320210,0xa98a87a76ba5a65b54ab3b439a0a30320210,0xba6a96986876b65b54ab3b439a0a30320210,0xa98ba6a86876b65b54ab3b439a0a30320210,0xba8a98b86876b65b54ab3b439a0a30320210,0xba9b98b86876b65b54ab3b439a0a30320210,0x987ba6a96976b65b54ab3b439a0a30320210,0xba9987b96976b65b54ab3b439a0a30320210,0xa97987ba6a76b65b54ab3b439a0a30320210,0xa98a87ba6a76b65b54ab3b439a0a30320210,0xba7a97987b76b65b54ab3b439a0a30320210,0xba9b97987b76b65b54ab3b439a0a30320210,0xa98ba7a87b76b65b54ab3b439a0a30320210,0xba8a98b87b76b65b54ab3b439a0a30320210,0xba9b98b87b76b65b54ab3b439a0a30320210,0xab7b97987a75765a53543ba09b0a30320210,0xab8b98a87a75765a53543ba09b0a30320210,0xb98ab7b87a75765a53543ba09b0a30320210,0xb97987ab5b75765a53543ba09b0a30320210,0xb98b87ab5b75765a53543ba09b0a30320210,0xab8b98876a85865a53543ba09b0a30320210,0xab6b96986876a65a53543ba09b0a30320210,0xab8b98a86876a65a53543ba09b0a30320210,0xb98ab6b86876a65a53543ba09b0a30320210,0xab7b97987a76a65a53543ba09b0a30320210,0xab8b98a87a76a65a53543ba09b0a30320210,0xb98ab7b87a76a65a53543ba09b0a30320210,0xb97987ab6b76a65a53543ba09b0a30320210,0xb98b87ab6b76a65a53543ba09b0a30320210,0xb98b86876ab5b65a53543ba09b0a30320210,0xb97987b76ab5b65a53543ba09b0a30320210,0xb98b87b76ab5b65a53543ba09b0a30320210,0xb97987ab6b76654a63643ba09b0a30320210,0xb98b87ab6b76654a63643ba09b0a30320210,0xb98b87ab4b74764654a43ba09b0a30320210,0xab8b98a86876a64654a43ba09b0a30320210,0xb98ab6b86876a64654a43ba09b0a30320210,0xab7b97987a76a64654a43ba09b0a30320210,0xab8b98a87a76a64654a43ba09b0a30320210,0xb98ab7b87a76a64654a43ba09b0a30320210,0xb97987ab6b76a64654a43ba09b0a30320210,0xb98b87ab6b76a64654a43ba09b0a30320210,0xb98b86876ab4b64654a43ba09b0a30320210,0xb97987b76ab4b64654a43ba09b0a30320210,0xb98b87b76ab4b64654a43ba09b0a30320210,0xb98ab7b87765a74754a43ba09b0a30320210,0xb98ab5b85875765a54a43ba09b0a30320210,0xab7b97987a75765a54a43ba09b0a30320210,0xab8b98a87a75765a54a43ba09b0a30320210,0xb98ab7b87a75765a54a43ba09b0a30320210,0xb97987ab5b75765a54a43ba09b0a30320210,0xb98b87ab5b75765a54a43ba09b0a30320210,0xab8b98876a85865a54a43ba09b0a30320210,0xab8b98a86876a65a54a43ba09b0a30320210,0xb98ab6b86876a65a54a43ba09b0a30320210,0xab7b97987a76a65a54a43ba09b0a30320210,0xab8b98a87a76a65a54a43ba09b0a30320210,0xb98ab7b87a76a65a54a43ba09b0a30320210,0xb97987ab6b76a65a54a43ba09b0a30320210,0xb98b87ab6b76a65a54a43ba09b0a30320210,0xb98b86876ab5b65a54a43ba09b0a30320210,0xb97987b76ab5b65a54a43ba09b0a30320210,0xb98b87b76ab5b65a54a43ba09b0a30320210,0xb97987b75765ab4b54a43ba09b0a30320210,0xb98b87b75765ab4b54a43ba09b0a30320210,0xb98b86876b65ab4b54a43ba09b0a30320210,0xb97987b76b65ab4b54a43ba09b0a30320210,0xb98b87b76b65ab4b54a43ba09b0a30320210,0xb98b87a76a64654a424329b0b707a0a20210,0xb98b87a75765a54a424329b0b707a0a20210,0xb98b87a76a65a54a424329b0b707a0a20210,0xb98b87a76a65a53543a329b0b707a0a20210,0xb98b87a76a64654a43a329b0b707a0a20210,0xb98b87a75765a54a43a329b0b707a0a20210,0xb98b87a76a65a54a43a329b0b707a0a20210,0xba8b87ab6b76a64654a424328a0980a20210,0xba8b86876ab4b64654a424328a0980a20210,0xba7a87b76ab4b64654a424328a0980a20210,0xba8b87b76ab4b64654a424328a0980a20210,0xba8b87ab5b75765a54a424328a0980a20210,0xba8b87ab6b76a65a54a424328a0980a20210,0xba7a87b76ab5b65a54a424328a0980a20210,0xba8b87b76ab5b65a54a424328a0980a20210,0xba8b87b75765ab4b54a424328a0980a20210,0xba8b87b76b65ab4b54a424328a0980a20210,0xa87ba6a76b64654ab2b424328a0980a20210,0xba7a87b76b64654ab2b424328a0980a20210,0xa87ba5a75765b54ab2b424328a0980a20210,0xba7a87b75765b54ab2b424328a0980a20210,0xba8b87b75765b54ab2b424328a0980a20210,0xa87a76ba5a65b54ab2b424328a0980a20210,0xba8b86876b65b54ab2b424328a0980a20210,0xa87ba6a76b65b54ab2b424328a0980a20210,0xba7a87b76b65b54ab2b424328a0980a20210,0xba8b87b76b65b54ab2b424328a0980a20210,0xba8b87ab5b75765a53543a328a0980a20210,0xba8b87ab6b76a65a53543a328a0980a20210,0xba7a87b76ab5b65a53543a328a0980a20210,0xba8b87b76ab5b65a53543a328a0980a20210,0xba7a87b75765ab3b53543a328a0980a20210,0xba8b87b75765ab3b53543a328a0980a20210,0xa87ba6a76b65ab3b53543a328a0980a20210,0xba7a87b76b65ab3b53543a328a0980a20210,0xba8b87b76b65ab3b53543a328a0980a20210,0xba8b87ab6b76a64654a43a328a0980a20210,0xba7a87b76ab4b64654a43a328a0980a20210,0xba8b87b76ab4b64654a43a328a0980a20210,0xba8b87ab5b75765a54a43a328a0980a20210,0xba8b87ab6b76a65a54a43a328a0980a20210,0xba7a87b76ab5b65a54a43a328a0980a20210,0xba8b87b76ab5b65a54a43a328a0980a20210,0xa87b76b657b4a74b54a43a328a0980a20210,0xba8b87b75765ab4b54a43a328a0980a20210,0xa87ba6a76b65ab4b54a43a328a0980a20210,0xba7a87b76b65ab4b54a43a328a0980a20210,0xba8b87b76b65ab4b54a43a328a0980a20210,0xba7a87b76b64654ab3b43a328a0980a20210,0xba8b87b76b64654ab3b43a328a0980a20210,0xba8b87b75765b54ab3b43a328a0980a20210,0xba7a87b76b65b54ab3b43a328a0980a20210,0xba8b87b76b65b54ab3b43a328a0980a20210,0xba8b87b76b65b53543ab2b328a0980a20210,0xba8b87b76b64654b43ab2b328a0980a20210,0xba8b87b76b65b54b43ab2b328a0980a20210,0xb87ab5b75765a53543a32ba08b0980a20210,0xab7b87a76a65a53543a32ba08b0980a20210,0xb87ab6b76a65a53543a32ba08b0980a20210,0xb87b76ab5b65a53543a32ba08b0980a20210,0xb87b76b65ab3b53543a32ba08b0980a20210,0xab7b87a76a64654a43a32ba08b0980a20210,0xb87ab6b76a64654a43a32ba08b0980a20210,0xab7b87a76a65a54a43a32ba08b0980a20210,0xb87ab6b76a65a54a43a32ba08b0980a20210,0xb87b76ab5b65a54a43a32ba08b0980a20210,0xba9b98ab6b86876a65a53543a329a0a20210,0xba9b98ab7b87a76a65a53543a329a0a20210,0xb98b879b6a96b76a65a53543a329a0a20210,0xba9b98b87ab6b76a65a53543a329a0a20210,0xba8a98b86876ab5b65a53543a329a0a20210,0xba9b98b86876ab5b65a53543a329a0a20210,0xba7a97987b76ab5b65a53543a329a0a20210,0xba9b97987b76ab5b65a53543a329a0a20210,0xa98ba7a87b76ab5b65a53543a329a0a20210,0xba8a98b87b76ab5b65a53543a329a0a20210,0xba9b98b87b76ab5b65a53543a329a0a20210,0xa98ba6a86876b65ab3b53543a329a0a20210,0xba8a98b86876b65ab3b53543a329a0a20210,0xa98a87ba6a76b65ab3b53543a329a0a20210,0xba9b97987b76b65ab3b53543a329a0a20210,0xa98ba7a87b76b65ab3b53543a329a0a20210,0xba8a98b87b76b65ab3b53543a329a0a20210,0xba9b98b87b76b65ab3b53543a329a0a20210,0xba9b98ab7b87a76a64654a43a329a0a20210,0xba8a98b87ab6b76a64654a43a329a0a20210,0xba9b98b87ab6b76a64654a43a329a0a20210,0xa98ba7a87b76ab4b64654a43a329a0a20210,0xba8a98b87b76ab4b64654a43a329a0a20210,0xba9b98b87b76ab4b64654a43a329a0a20210,0xba9b98ab7b87a75765a54a43a329a0a20210,0xba8a98b87ab5b75765a54a43a329a0a20210,0xba9b98b87ab5b75765a54a43a329a0a20210,0xba9b98ab6b86876a65a54a43a329a0a20210,0xba9b98ab7b87a76a65a54a43a329a0a20210,0xb98b879b6a96b76a65a54a43a329a0a20210,0xba8a98b87ab6b76a65a54a43a329a0a20210,0xba9b98b87ab6b76a65a54a43a329a0a20210,0xa98b87b768b5a85b65a54a43a329a0a20210,0xba9b98b86876ab5b65a54a43a329a0a20210,0xa98ba7a87b76ab5b65a54a43a329a0a20210,0xba8a98b87b76ab5b65a54a43a329a0a20210,0xba9b98b87b76ab5b65a54a43a329a0a20210,0xba8a98b87b75765ab4b54a43a329a0a20210,0xba9b98b87b75765ab4b54a43a329a0a20210,0xba9b98b86876b65ab4b54a43a329a0a20210,0xba8a98b87b76b65ab4b54a43a329a0a20210,0xba9b98b87b76b65ab4b54a43a329a0a20210,0xba9b98b87b76b65b54ab3b43a329a0a20210,0xa98a87a76ba5a65b53543ab2b329a0a20210,0xa98a87a76ba4a64654b43ab2b329a0a20210,0xa98a87ba6a76b64654b43ab2b329a0a20210,0xa98a87a76a65ba4a54b43ab2b329a0a20210,0xa98a87ba5a75765b54b43ab2b329a0a20210,0xa98ba7a87b75765b54b43ab2b329a0a20210,0xa98a87a76ba5a65b54b43ab2b329a0a20210,0xa98ba6a86876b65b54b43ab2b329a0a20210,0xa98a87ba6a76b65b54b43ab2b329a0a20210,0xba7a97987b76b65b54b43ab2b329a0a20210,0xa98ba7a87b76b65b54b43ab2b329a0a20210,0xba8a98b87b76b65b54b43ab2b329a0a20210,0xba9b98b87b76b65b54b43ab2b329a0a20210,0xb98b87b76b65b54b43a32a219b0b303a0a10,0xba9b98b87ab6b76a65a54a43a32a219a0a10,0xba9b98b87b76ab5b65a54a43a32a219a0a10,0xba9b98b87b76b65ab4b54a43a32a219a0a10]
def floors : Array Nat:=#[12803,12338,13338,11873,11518]
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open Geometry.Basic (cross length vsub)
open Geometry.Radial (sqDist_swap)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open Geometry.Rod.TwoLayerBoundaryCount (length_le_radius_of_sqDist_le)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
abbrev V:=Fin 12
abbrev Cell:=Fin 471
abbrev Pair:=V×V
def corner (k : Cell) (f : Fin 12) (h : Fin 3) : V:=((((oriented.getD k.val 0) >>> (12*f.val+4*h.val))%16 : Nat) : V)
def vertex (j : Shell) : V:=Fin.castAdd 2 j
def edge (a b : V) (e : Pair) : ℤ:=(if e=(a,b) then 1 else 0)-(if e=(b,a) then 1 else 0)
def cycle (k : Cell) (f : Fin 12) (e : Pair) :=edge (corner k f 0) (corner k f 1) e+edge (corner k f 1) (corner k f 2) e+edge (corner k f 2) (corner k f 0) e
def floorAt (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) : ℚ:=(floors.getD (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.sourceProfiles.idxOf (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.codeProfile (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.exteriorCode i))) 0:ℚ)/1000

theorem table : oriented.size=471 ∧ (∀ k f,({corner k f 0,corner k f 1,corner k f 2}:Finset V)=Central.Classification.SeventeenCentral.Network.faceAt k f) ∧
    (∀ k e,(∑ j : Shell,edge (vertex j) (vertex (j+1)) e)=∑ f : Fin 12,cycle k f e) ∧
    ∀ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,0<floorAt i ∧ floorAt i≤12*top:=by native_decide

def value (x : V→Point) (c : Pair→ℤ) : ℝ:=∑ e,(c e:ℝ)*(cross (x e.1) (x e.2)/2)
theorem value_sum {ι : Type*} [Fintype ι] (x : V→Point) (c : ι→Pair→ℤ) :
    value x (fun e=>∑ i,c i e)=∑ i,value x (c i):=by unfold value;simp only [Int.cast_sum,Finset.sum_mul];rw [Finset.sum_comm]
theorem value_edge (x : V→Point) (a b : V) : value x (edge a b)=cross (x a) (x b):=by
  have rev:cross (x b) (x a)= -cross (x a) (x b):=by dsimp [cross];ring
  simp [value,edge,sub_mul,Finset.sum_sub_distrib,ite_mul,rev]
  ring
theorem value_cycle (x : V→Point) (k : Cell) (f : Fin 12) :
    value x (cycle k f)=twice (x (corner k f 0)) (x (corner k f 1)) (x (corner k f 2)):=by
  have add (a b : Pair→ℤ) : value x (fun e=>a e+b e)=value x a+value x b:=by simp [value,add_mul,Finset.sum_add_distrib]
  unfold cycle;rw [add,add,value_edge,value_edge,value_edge];rfl

theorem core_stokes (k : Cell) (x : V→Point) :
    2*area (x∘vertex)=∑ f : Fin 12,twice (x (corner k f 0)) (x (corner k f 1)) (x (corner k f 2)):=by
  have eq:=congrArg (value x) (funext (table.2.2.1 k))
  rw [value_sum,value_sum] at eq;simp_rw [value_edge,value_cycle] at eq
  unfold area;simp only [Function.comp_apply];linarith only [eq]

def old (a b : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Shell) : Shell:=
  if a.2.1 then a.1-(if b.2.1 then b.1-j else b.1+j) else (if b.2.1 then b.1-j else b.1+j)-a.1
theorem transport : ∀ (a b : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Shell),
    Central.Classification.SeventeenCentral.Catalog.permute a (vertex (old a b j))=Central.Classification.SeventeenCentral.Catalog.permute b (vertex j) ∧
    old a b (j+1)=if a.2.1=b.2.1 then old a b j+1 else old a b j-1 :=by native_decide
theorem bij : ∀ a b,Function.Injective (old a b):=by native_decide
theorem reverse_area (a b : Central.Classification.SeventeenCentral.Catalog.Pose) (x : Shell→Point) :
    area (x∘old a b)=(if a.2.1=b.2.1 then area x else -area x):=by
  let E:=Equiv.ofBijective (old a b) ⟨bij a b,Finite.surjective_of_injective (bij a b)⟩
  unfold area
  by_cases dir:a.2.1=b.2.1
  · simp only [Function.comp_apply,fun j=>((transport a b j).2.trans (ite_eq_left dir)),ite_eq_left dir]
    exact congrArg (fun v : ℝ => v / 2) (Equiv.sum_comp E (fun j => cross (x j) (x (j+1))))
  · simp only [Function.comp_apply,fun j=>((transport a b j).2.trans (ite_eq_right dir)),ite_eq_right dir]
    have walk : (∑ j, cross (x (old a b j)) (x (old a b j - 1))) =
        ∑ j, cross (x j) (x (j - 1)) :=
      Equiv.sum_comp E (fun j => cross (x j) (x (j - 1)))
    rw [walk]
    have rev (t : Shell) : cross (x t) (x (t-1))= -cross (x (t-1)) (x ((t-1)+1)):=by rw [sub_add_cancel];dsimp [cross];ring
    have reindex:(∑ t : Shell,cross (x (t-1)) (x ((t-1)+1)))=∑ t : Shell,cross (x t) (x (t+1)):=by
      simpa only [sub_eq_add_neg, Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (-(1:Shell))) (fun j=>cross (x j) (x (j+1)))
    simp_rw [rev];rw [Finset.sum_neg_distrib,reindex];ring

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem central (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r) (loc : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U) :
    area (shellPoint U)≤12*(top:ℝ)*r^2 :=by
  let b:=backwards C.cumulative.flip p;let e:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d;let x:=fun t : V=>e (Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose t)
  obtain ⟨t,_,_,site,_⟩:=loc
  obtain ⟨H,faces,_⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.actual_diagram D M cap b
  have L : CappedMinimum 29 n r e := by
    cases h : b with
    | false => simpa only [e, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers, h, Bool.false_eq_true, ite_false] using M
    | true => simpa only [e, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers, h, ite_true] using DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  have pts (j : Shell) : shellPoint U j=(x∘vertex∘old C.pose p) j:=by
    rw [shellPoint,site,show Central.Classification.SeventeenCentral.Annular.sh j=Central.Classification.SeventeenCentral.Annular.inner (vertex j) from rfl,center_at_pose]
    change e (C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute p (vertex j)))=e (C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose (vertex (old C.pose p j))))
    rw [(transport C.pose p j).1]
  have one (f : Fin 12) : |twice (x (corner C.key f 0)) (x (corner C.key f 1)) (x (corner C.key f 2))|≤2*(top:ℝ)*r^2:=by
    let a:=corner C.key f 0;let b:=corner C.key f 1;let c:=corner C.key f 2;let v:=Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose
    have real:Central.Classification.SeventeenCentral.Network.central C.labels C.key C.pose f∈onBlock D.labels.1 Q:=by
      rw [←Central.Classification.SeventeenCentral.Network.central_image C.labels C.key C.pose C.agrees]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ f)
    have truth : ({v a,v b,v c}:Finset (Fin n))∈H.labels.1:=by
      have h:({a,b,c}:Finset V).map v=Central.Classification.SeventeenCentral.Network.central C.labels C.key C.pose f:=congrArg (Finset.map v) (table.2.1 C.key f)
      simp only [Finset.map_insert,Finset.map_singleton] at h
      rw [h,faces];exact (Finset.mem_filter.mp real).1
    obtain ⟨w,_,rods⟩:=H.face_rods L.covering truth
    have pay (q : V) (mem : v q∈({v a,v b,v c}:Finset (Fin n))) : length (vsub w (x q))≤r:=
      length_le_radius_of_sqDist_le L.covering.1 ((sqDist_swap w (x q)).trans_le (rods _ mem).1)
    have ha:=pay a (by simp);have hb:=pay b (by simp);have hc:=pay c (by simp)
    have up:=triangle_budget w (x a) (x b) (x c) ha hb hc
    have dn:=triangle_budget w (x c) (x b) (x a) hc hb ha
    have neg:twice (x c) (x b) (x a)= -twice (x a) (x b) (x c):=by dsimp [twice,cross];ring
    rw [neg] at dn;apply abs_le.mpr;constructor <;> nlinarith only [dn,up,mul_le_mul_of_nonneg_right sharp (sq_nonneg r)]
  have agg:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>one f)
  have absAll:=Finset.abs_sum_le_sum_abs (fun f=>twice (x (corner C.key f 0)) (x (corner C.key f 1)) (x (corner C.key f 2))) Finset.univ
  rw [←core_stokes] at absAll
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at agg
  rw [funext pts,show x∘vertex∘old C.pose p=(x∘vertex)∘old C.pose p from rfl,reverse_area]
  have bound:=abs_le.mp (absAll.trans agg)
  split <;> linarith only [bound.1,bound.2]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea
