module

public import DiskCovering.N29.Lower.B16.K10.PortInput
public import DiskCovering.N29.Lower.Residual.Twelve.HermitianForm
public import DiskCovering.N29.Lower.B16.K10.DiskArea
public import DiskCovering.N29.Lower.Residual.EnergyOrdering
meta import DiskCovering.N29.Lower.B16.K10.PortInput
meta import DiskCovering.N29.Lower.Residual.Twelve.HermitianForm
meta import DiskCovering.N29.Lower.B16.K10.DiskArea

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports
open Geometry.Basic (cross dot vsub)
open Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical BigOperators
noncomputable section
abbrev V:=Fin 27
def co (x : Fin 13) : V:=Fin.castAdd 14 x
def shellNode (x : Shell) : V:=co (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite x)
def witnessId (x : Fin 14) : V:=⟨13+x.val,by omega⟩
def rr (p : Port) (i j : Shell):=re p (j-i)
def ii (p : Port) (i j : Shell):=im p (j-i)
def mass (s : Shape) (p : Port) :=∑ e : Rod,fee s p e
def bonds (s : Shape) (p : Port) : Terms 27 :=all fun e : Rod=>
  weight (fee s p e) (atom (.sq (co (labelAt s e)) (witnessId (faceId e))))
@[no_expose] def bondsWithRanks (s : Shape) (p : Port) : Terms 27 :=
  let ranks := (ranked s).toArray
  all fun e : Rod =>
    let t := triangles.getD (ranks[(faceId e).val]?.getD 286) (0,0,0)
    let label := if e.val%3=0 then t.1 else if e.val%3=1 then t.2.1 else t.2.2
    weight (fee s p e) (atom (.sq (co label) (witnessId (faceId e))))

@[csimp] theorem bonds_eq_withRanks : bonds = bondsWithRanks := by
  funext s p
  simp [bonds, bondsWithRanks, labelAt, rank]

def shellTerms (p : Port) : Terms 27 :=all fun i : Shell=>all fun j : Shell=>
  weight (rr p i j) (atom (.scalar (shellNode i) (shellNode j)))++weight (-(ii p i j:ℚ)) (atom (.determinant (shellNode i) (shellNode j)))
def form (s : Shape) (p : Port) : Terms 27:=weight (den p) (bonds s p)++
  weight (-(mass s p:ℚ)) (shellTerms p)++atom (.scalar (shellNode 0) (shellNode 0))
def checked (s : Shape) (p : Port) :=checkReindexed (Equiv.addRight (14:V)) (form s p)
theorem positive (s : Shape) (p : Port) : 0 < mass s p := by
  exact Finset.sum_pos (fun _ _=>prices _ _ _) Finset.univ_nonempty
theorem sums : ∀ k : Port,(∀ i,∑ j,rr k i j=0) ∧ (∀ j,∑ i,rr k i j=0) ∧
    (∀ i,∑ j,ii k i j=0) ∧ (∀ j,∑ i,ii k i j=0) :=by native_decide
def raw (k : Port) (z : Shell→Point) : ℝ := ∑ i, ∑ j, ((rr k i j : ℝ) * dot (z i) (z j) - (ii k i j : ℝ) * cross (z i) (z j))

theorem shift (k : Port) (z : Shell→Point) (p : Point) : raw k (fun i=>vsub (z i) p)=raw k z := by
  obtain ⟨lr,rc,li,ic⟩:=sums k
  have R:=cancel (k:=fun i j=>(rr k i j:ℝ)) (fun i=>by exact_mod_cast lr i) (fun j=>by exact_mod_cast rc j)
    (fun i=> -dot (z i) p) (fun j=> -dot p (z j)) (dot p p)
  have I:=cancel (k:=fun i j=>(ii k i j:ℝ)) (fun i=>by exact_mod_cast li i) (fun j=>by exact_mod_cast ic j)
    (fun i=> -cross (z i) p) (fun j=> -cross p (z j)) (0:ℝ)
  have «local» (i j : Shell) :
      (rr k i j:ℝ)*dot (vsub (z i) p) (vsub (z j) p)-(ii k i j:ℝ)*cross (vsub (z i) p) (vsub (z j) p)=
      ((rr k i j:ℝ)*dot (z i) (z j)-(ii k i j:ℝ)*cross (z i) (z j))+
      (rr k i j:ℝ)*(-dot (z i) p + (-dot p (z j))+dot p p)-
      (ii k i j:ℝ)*(-cross (z i) p + (-cross p (z j))+0) := by dsimp [dot,cross,vsub];ring
  calc
    _=(raw k z+(∑ i,∑ j,(rr k i j:ℝ)*(-dot (z i) p + (-dot p (z j))+dot p p)))-
       (∑ i,∑ j,(ii k i j:ℝ)*(-cross (z i) p + (-cross p (z j))+0)) := by
          simp only [raw,«local»,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _=_ := by rw [R,I];ring

theorem grounded (s : Shape) (k : Port) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt s e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    let z' := fun i=>vsub (z i) (z (shellNode 0))
    z' (shellNode 0)=(0,0) ∧ value z' (bonds s k)≤(mass s k:ℝ)*r^2 ∧
    value z' (shellTerms k)=raw k (fun i=>z (shellNode i)) := by
  let p:=z (shellNode 0)
  let z' := fun i=>vsub (z i) p
  have pin : z' (shellNode 0)=(0,0) := by ext <;> simp [z',p,vsub]
  have lengths (i j : V) : sqDist (z' i) (z' j)=sqDist (z i) (z j) := by dsimp [z',vsub,sqDist];ring
  have star : value z' (bonds s k)≤(mass s k:ℝ)*r^2 := by
    simp only [bonds,value_all,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value, Rat.cast_natCast, lengths]
    simp only [mass,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left (legs e) (Nat.cast_nonneg _))
  have term : value z' (shellTerms k)=raw k (fun i=>z (shellNode i)) := by
    simp only [shellTerms,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_intCast,Rat.cast_neg,
      neg_mul,←sub_eq_add_neg]
    exact shift k (fun i=>z (shellNode i)) p
  exact ⟨pin,star,term⟩

theorem upper (s : Shape) (k : Port) (ok : checked s k=true) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt s e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    raw k (fun i=>z (shellNode i))≤(den k:ℝ)*r^2 := by
  let z':=fun i=>vsub (z i) (z (shellNode 0))
  obtain ⟨pin,star,term⟩:=grounded s k z legs
  have non:=checkReindexed_sound (L:=form s k) ok z'
  change z' (shellNode 0) = (0, 0) at pin
  change value z' (shellTerms k) = raw k (fun i => z (shellNode i)) at term
  simp only [form,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_neg,Rat.cast_natCast] at non
  rw [pin, term] at non
  have zero : dot (0,0) (0,0)=0 := by norm_num [dot]
  rw [zero,add_zero] at non
  have den_pos : 0<(den k:ℝ) := by exact_mod_cast read_ok.2 k
  have cash:=mul_le_mul_of_nonneg_left star den_pos.le
  have weight_pos : 0<(mass s k:ℝ) := by exact_mod_cast positive s k
  apply (mul_le_mul_iff_right₀ weight_pos).mp
  nlinarith only [non,cash]

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (edges two)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (cross length)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient dist_orient)
open scoped BigOperators Classical
noncomputable section
variable {r : ℝ}
theorem Wallet.transport {z u : Node→Point} {j : Shell} {n : Nat} (w : Wallet z j r n)
    (eq : ∀ t : Shell,u (shell t)=z (shell t)) : Wallet u j r n := by
  have a : actualQuad u j = actualQuad z j := by
    let edges := [(shell j,shell (j+1)),(shell (j+1),shell (j+2)),
      (shell (j+2),shell (j+3)),(shell (j+3),shell j)]
    change (edges.map (fun e => cross (u e.1) (u e.2)/2)).sum =
      (edges.map (fun e => cross (z e.1) (z e.2)/2)).sum
    simp only [edges,List.map_cons,List.map_nil,eq]
  have p : u∘shell=z∘shell := funext eq
  exact ⟨by simpa only [eq] using w.chord,a.symm ▸ w.nonnegative,a.symm ▸ w.area,by simpa only [p,a] using w.residue⟩

theorem cap_expense {z : Node→Point} {w : List Nat} {j : Shell} {m k : Fin 4} {G : Group} {n : Nat}
    (bank : Wallet z j r n) (sz : 2≤n ∧ (m=3 → n=4)) (id : same G.terms (capForm w j k))
    (rate : capRate m k≤G.cap) (only : k=3→m=3) :
    eval z G.terms ≤ (G.cap:ℝ)*r^2 := by
  have q : (capRate m k:ℝ)≤(G.cap:ℝ) := by exact_mod_cast rate
  apply le_trans _ (mul_le_mul_of_nonneg_right q (sq_nonneg r))
  rw [equal_value z id]
  have rem := bank.residue
  have paid := bank.area
  have amount := bank.nonnegative
  have cap := mul_nonneg (by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]:0≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)) (sq_nonneg r)
  have nR : (2:ℝ)≤(n:ℝ) := by exact_mod_cast sz.1
  have max12 := mul_le_mul_of_nonneg_right (sub_le_sub_left nR (14:ℝ)) cap
  have four : (4:ℝ)≤4*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-119/100 := by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  have fee:=mul_le_mul_of_nonneg_right four (sq_nonneg r)
  fin_cases k
  · simpa [capForm,capRate,quadForm,polygon_price,actualQuad] using paid
  · simpa [capForm,capRate,quadForm,polygon_price,actualQuad] using neg_nonpos.mpr amount
  · change eval z (areaForm w 1 ++ quadForm (-1) j) ≤ _
    rw [value_add,area_values,quadForm,polygon_price]
    by_cases h : m=3
    · have n4:=sz.2 h
      subst n
      norm_num [capRate,h,actualQuad] at rem ⊢
      exact rem
    · simp [capRate,h,actualQuad] at *;linarith only [rem,max12]
  · have h:=only (by decide)
    have n4:=sz.2 h
    subst n
    change eval z (areaForm w 1) ≤ _
    rw [area_values]
    simp [capRate] at *;linarith only [rem,paid,fee]

variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {f : Bool} {a : Shell}
theorem cap_excludes (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (auto : Autonomous d mark r D.labels Q) (none : ∀ t∈D.labels.1,¬t⊆positiveOwners d)
    (count : (onBlock D.labels.1 Q).card≤14) (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    {control : Row} (Z : Frame W.drawing control x f a) {j : Shell} {nCap : Nat} (bank : Wallet Z.z j r nCap)
    {e : Family} {m : Fin 4} {c : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice} {sheet : Row} (read : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup c=some sheet)
    (checked : physicalCapRow e j m sheet) (sz : 2≤nCap ∧ (m=3 → nCap=4))
    (chart : chartOK W.g x f a sheet.word=true) (stamp : areaStamp W.g x f a sheet.word)
    (p : Site13 → Point) (shells : ∀ t : Shell,p (shell13 t)=Z.z (shell t))
    (common : ∀ t∈quads j m,∃ q : Point,∀ i∈t,sqDist (p i) q≤r^2) : False := by
  obtain ⟨wordEq,kind,tag,rods,geom,fees⟩ := checked
  let patch := capPatch sheet j m
  obtain ⟨base⟩:=realize W.drawing (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.annular patch) x f a rods chart
  have agree (i : Shell) : Z.z (shell i)=base.z (shell i) := by rw [Z.shellAt,base.shellAt]
  have tags : ∀ (j : Shell) (m : Fin 4),
      (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.triples (corners j m))=quads j m := by native_decide
  obtain ⟨ext⟩ := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.extend base (fun i=>(shells i).trans (agree i)) (by
    intro t ht
    change t.val<(DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.triples (corners j m)).length at ht
    change ∃ w,∀ i∈(DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.triples (corners j m)).getD t.val ∅,_
    rw [tags] at ht ⊢
    apply common
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht]) geom
  have match' (i : Shell) : ext.z (shell i)=Z.z (shell i) := by rw [ext.shellAt,Z.shellAt]
  have walletNew := bank.transport match'
  let full : Frame W.drawing sheet x f a := {
    z := ext.z
    rods := by
      intro s hs
      by_cases special : chordLeg j s
      · obtain ⟨one,two,cost⟩:=special;rw [one,two,cost];exact walletNew.chord
      · exact ext.rods s (List.mem_filter.mpr ⟨hs,by simp [special]⟩)
    units := ext.units
    winding := ext.winding
    apexAddress := ext.apexAddress
    handAt := ext.handAt
    ownerAt := ext.ownerAt
    shellAt := ext.shellAt }
  apply DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.reject_choice read M.covering.1 cap (⟨full.rods,full.units,full.winding,?_⟩ : Placement sheet full.z r)
  intro g hg
  rcases fees g hg with (rad|aff|ar)|⟨k,which,rate,id⟩
  · exact radial_paid W full M cap g.1 rad
  · exact affine_paid W full A Y auto M coarse cap none g.1 aff
  · exact area_paid W full A Y M cap auto none count identity stamp g.1 ar
  · dsimp only [full]
    exact cap_expense walletNew sz id rate which
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
def spin (f:Bool) (a i:Fin 10):Fin 10:=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a i
open scoped BigOperators Classical
noncomputable section

theorem symmetry : ∀ (k : Port) (b : Bool) (s i j : Shell),
    rr k (spin b s i) (spin b s j)=rr k i j ∧
    ii k (spin b s i) (spin b s j)=(if b then -ii k i j else ii k i j) := by native_decide

theorem reindex (k : Port) (b : Bool) (s : Shell) (x : Shell→Point) :
    raw k (x∘spin b s)=raw k (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b∘x) :=by
  let m:=spin b s
  let y:=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b∘x
  have inject : Function.Injective m:=by
    intro i j h
    exact (by decide : ∀ (f : Bool) (t i j : Shell),spin f t i=spin f t j→i=j) b s i j h
  let E:=Equiv.ofBijective m ⟨inject,Finite.surjective_of_injective inject⟩
  let term:=fun i j=>(rr k i j:ℝ)*dot (y i) (y j)-(ii k i j:ℝ)*cross (y i) (y j)
  have row (i j : Shell) : (rr k i j:ℝ)*dot (x (m i)) (x (m j))-(ii k i j:ℝ)*cross (x (m i)) (x (m j))=term (E i) (E j):=by
    change _=(rr k (m i) (m j):ℝ)*dot (y (m i)) (y (m j))-(ii k (m i) (m j):ℝ)*cross (y (m i)) (y (m j))
    obtain ⟨a,c⟩:=symmetry k b s i j
    rw [a,c];cases b <;> simp [y,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,cross,dot]; ring
  unfold raw
  change (∑ i,∑ j,((rr k i j:ℝ)*dot (x (m i)) (x (m j))-(ii k i j:ℝ)*cross (x (m i)) (x (m j))))=∑ i,∑ j,term i j
  simp_rw [row]
  calc
    _ = ∑ i,∑ j,term (E i) j := Finset.sum_congr rfl (fun i _ => E.sum_comp (term (E i)))
    _ = _ := E.sum_comp (fun i => ∑ j,term i j)

variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16} {W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {hk:k=10}
theorem at_source (M:CappedMinimum 29 n r d) (L:Placement D Q W hk) (s:Shape) (same:index s=L.index)
    (u:Port) (pass:checked s u=true) (mirror:Bool) :
    raw u (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient mirror ∘ fun j=>d (L.label (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j)))≤(den u:ℝ)*r^2:=by
  have trueFace (f:Face):(faceAt s f).map L.label∈D.labels.1:=by
    have hm:=member s f
    rw [same] at hm
    have mapped:=Finset.mem_image_of_mem (fun F:DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Face=>F.map L.label) hm
    rw [L.faces] at mapped
    exact (Finset.mem_filter.mp mapped).1
  choose w inside obs using fun f=>D.face_rods M.covering (trueFace f)
  let y:=fun j:Fin 13=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient mirror (d (L.label j))
  let z (j:V):=if h:j.val<13 then y ⟨j.val,h⟩ else Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient mirror (w ⟨j.val-13,by omega⟩)
  have core (j:Fin 13):z (co j)=y j:=by simp [z,co,j.isLt]
  have wit (f:Face):z (witnessId f)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient mirror (w f):=by simp [z,witnessId]
  have legs (e:Rod):sqDist (z (co (labelAt s e))) (z (witnessId (faceId e)))≤r^2:=by
    rw [core,wit];dsimp only [y];rw [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
    exact (obs _ _ (Finset.mem_map.mpr ⟨_,(corners s (faceId e)).2 e rfl,rfl⟩)).1
  simpa only [shellNode,core,y,Function.comp_def] using upper s u pass z legs

def Physical (W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10):Prop :=
  ∀ (u:Port) (f:Bool) (a:Shell),raw u (fun j=>d (v (W.perm ((finCongr hk).symm (spin f a j)))))≤(den u:ℝ)*r^2

theorem measured (M:CappedMinimum 29 n r d) (L:Placement D Q W hk) (s:Shape) (same:index s=L.index)
    (paid:∀u,checked s u=true):Physical W hk:=by
  intro u f a
  obtain ⟨b,t,align⟩:= (by native_decide : ∀ (f:Bool) (a:Shell) (g:Bool) (v:Shell),
      ∃ (b:Bool) (t:Shell),∀ j:Shell,spin g v (spin b t j)=spin f a j) f a (reverse L.pose) (start L.pose)
  let x:=fun j:Shell=>d (L.label (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j))
  have eq:(fun j=>d (v (W.perm ((finCongr hk).symm (spin f a j)))))=x ∘ spin b t:=by
    funext j
    dsimp only [x,Function.comp_apply]
    rw [L.shell]
    change d (v (W.perm ((finCongr hk).symm (spin f a j))))=d (v (W.perm ((finCongr hk).symm (spin (reverse L.pose) (start L.pose) (spin b t j)))))
    rw [align]
  rw [eq,reindex]
  exact at_source M L s same u (paid u) b
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports
