module

public import DiskCovering.N29.Lower.B17.K11.EarLedger
meta import DiskCovering.N29.Lower.B17.K11.EarLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim cycleNext positiveOwners switchPoint tripleArea)
open DiskCovering.N29.Lower.B17.Classification.SeventeenEleven (MarkedRing)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Exact.Interval Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ}
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {i : Slot}

theorem owner_step_of_large (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=17) (large : ∀ k,1<length (scaled d (ownerAt D hb k))) (i : Slot) :
    let a := scaled d (ownerAt D hb i)
    let b := scaled d (ownerAt D hb (nextOwner i))
    0≤cross a b ∧ Geometry.Basic.SignedAngle.value a b=ownerTurn D hb i ∧
      ownerTurn D hb i≤DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length a)+DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length b) := by
  let j := finCongr hb.symm i
  have shift {b : ℕ} (h : b=17) (i : Slot) : cycleNext (finCongr h.symm i)=finCongr h.symm (nextOwner i) := by
    subst b; exact (show ∀ i : Slot,cycleNext i=nextOwner i by decide) i
  have ne : D.owner j≠D.owner (cycleNext j) := D.listed.1.ne (by rw [shift hb i];exact (finCongr hb.symm).injective.ne ((show ∀ i : Slot,i≠nextOwner i by decide) i))
  have left := DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross L D.arcs ne
  rw [shift hb i] at left
  let x := ownerAt D hb i
  let y := ownerAt D hb (nextOwner i)
  have crossPos : 0≤cross (scaled d x) (scaled d y) := by
    have eq : cross (scaled d x) (scaled d y)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*cross (d x) (d y) := by dsimp [scaled,vsmul,cross];ring
    rw [eq];exact mul_nonneg (sq_nonneg _) left.le
  refine ⟨crossPos,ite_eq_left crossPos,?_⟩
  let u := switchPoint D.turns j
  let z := vsmul (B18.Classification.Eighteen.Chord.q:ℝ) u
  obtain ⟨unit,tie,leg⟩ := D.arcs.closed_arcs.switch_incidence L.covering j
  rw [shift hb i] at tie
  have ru : length z=(B18.Classification.Eighteen.Chord.q:ℝ) := by
    rw [show length z=(B18.Classification.Eighteen.Chord.q:ℝ)*length u from length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])]
    simp [u,length,unit]
  have ax : sqDist (scaled d x) z≤1 := by rw [sqDist_swap];exact DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.small L cap leg
  have by' : sqDist (scaled d y) z≤1 := by rw [sqDist_swap];exact DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.small L cap (tie ▸ leg)
  exact DiskCovering.N29.Lower.Classification.AnnularPrice.common_foot ru (large i) (large (nextOwner i)) ax by'

theorem ring_owner_step (T : MarkedRing D Q k) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=17) (i : Slot) :
    let a := scaled d (ownerAt D hb i)
    let b := scaled d (ownerAt D hb (nextOwner i))
    0≤cross a b ∧ Geometry.Basic.SignedAngle.value a b=ownerTurn D hb i ∧
      ownerTurn D hb i≤DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length a)+DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length b) := by
  apply owner_step_of_large D L cap hb _ i
  intro k
  have own := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ k)
  have h := T.owner_low _ own
  norm_num [B18.Classification.Eighteen.Chord.q] at h;linarith only [h]

theorem owner_step (T : Original D Q) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=17) (i : Slot) :
    let a := scaled d (ownerAt D hb i)
    let b := scaled d (ownerAt D hb (nextOwner i))
    0≤cross a b ∧ Geometry.Basic.SignedAngle.value a b=ownerTurn D hb i ∧
      ownerTurn D hb i≤DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length a)+DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length b) := by
  exact ring_owner_step (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) L cap hb i

def ringJumpNet (a : Orientation D.labels) (T : MarkedRing D Q k) (hb : (positiveOwners d).card=17) (i : Slot) (s : Fin n) :=
  let o := ownerAt D hb
  (cost 2:ℝ)+faceFlux D a T.x {s,o i,o (nextOwner (tip i))}-
    (adv:ℝ)*(ownerTurn D hb i+ownerTurn D hb (tip i))-ownerPay (length (scaled d (o i)))

def jumpNet (a : Orientation D.labels) (T : Original D Q) (hb : (positiveOwners d).card=17) (i : Slot) (s : Fin n) :=
  let o := ownerAt D hb
  (cost 2:ℝ)+faceFlux D a T.x {s,o i,o (nextOwner (tip i))}-
    (adv:ℝ)*(ownerTurn D hb i+ownerTurn D hb (tip i))-ownerPay (length (scaled d (o i)))

theorem ring_jump_local (T : MarkedRing D Q k) (s : Fin n) (non : s∉positiveOwners d)
    (genFace : triangle D hb i∈D.labels.1)
    (inFace : ({s,ownerAt D hb i,ownerAt D hb (nextOwner (tip i))}:Finset (Fin n))∈D.labels.1)
    (L : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ \ positiveOwners d)
    (a : Orientation D.labels) (pos : ∀ f,0<tripleArea d (a.val f)) :
    let o := ownerAt D hb
    let A := o i
      let C := o (nextOwner (tip i))
    let Z := scaled d
    let t := physical false (Z s) (Z A) (Z C)
    let p := decide (s∈neighbors D.labels.1 T.x)
    Inside (root .jump p p) t ∧ Edges t ∧ Extra .jump p p t ∧
      ringJumpNet a T hb i s=fee .jump p p t 0 0 := by
  let o := ownerAt D hb
  let A := o i
  let B := o (tip i)
  let C := o (nextOwner (tip i))
  let Z := scaled d
  have oj := (rim17 D hb).1
  have gen : triangle D hb i=({A,B,C}:Finset (Fin n)) := by simp [triangle,start,A,B,C,o]
  have orig : ({A,B,C}:Finset (Fin n))∈D.labels.1 := gen ▸ genFace
  have other : ({s,A,C}:Finset (Fin n))∈D.labels.1 := inFace
  have owns (k : Slot) : o k∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have distinct : A≠B ∧ B≠C ∧ A≠C := by
    have ns := (show ∀ i : Slot,i≠tip i ∧ tip i≠nextOwner (tip i) ∧ i≠nextOwner (tip i) by decide) i
    exact ⟨oj.ne ns.1,oj.ne ns.2.1,oj.ne ns.2.2⟩
  obtain ⟨ab,bc,ac⟩ := distinct
  have sa : s≠A := fun e => non (e ▸ owns i)
  have sb : s≠B := fun e => non (e ▸ owns (tip i))
  have sc : s≠C := fun e => non (e ▸ owns _)
  have unequal : ({A,B,C}:Finset (Fin n))≠{s,A,C} := by
    intro eq
    have mem : s∈({A,B,C}:Finset (Fin n)) := eq.symm ▸ Finset.mem_insert_self _ _
    simp [sa,sb,sc] at mem
  have opposite := D.incidences.recurs.original_opposite L orig other unequal ac ab bc.symm sa.symm sc.symm
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have rim : (A,B)∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have amount := DiskCovering.N29.Lower.Classification.OriginalArea.rim_raw a ab ac bc rim orig
  rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left orig] at amount
  have ogeom : 0<orient (d A) (d B) (d C) := by linarith only [amount,pos ⟨_,orig⟩]
  have actual : 0<orient (d A) (d C) (d s) := by
    change orient (d A) (d C) (d B)*orient (d A) (d C) (d s)<0 at opposite
    rw [Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_swap (d A) (d B) (d C)] at opposite
    exact (mul_pos_iff.mp (by linarith only [opposite] : 0<orient (d A) (d B) (d C)*orient (d A) (d C) (d s))).elim
      (fun h => h.2) (fun h => (not_lt_of_ge ogeom.le h.1).elim)
  have saEdge := adjacent_of_face other sa (by simp) (by simp)
  have scEdge := adjacent_of_face other sc (by simp) (by simp)
  have shell : s∈shell Q (positiveOwners d) D.labels.1 := Finset.mem_filter.mpr
    ⟨full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,non⟩,A,owns i,mem_neighbors.mp saEdge⟩
  have hp : 0<length (Z s) := by have l:=T.shell_low _ shell;norm_num [B18.Classification.Eighteen.Chord.q] at l;linarith only [l]
  have rng := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.ring_shell_range T shell
  have Ar := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.ring_owner_range T (owns i)
  have Cr := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.ring_owner_range T (owns (nextOwner (tip i)))
  have spoke (j : Slot) {k : Fin n} (adj : o j∈neighbors D.labels.1 k) :
      Contains deltaRange (Geometry.Basic.SignedAngle.value (Z k) (Z (o j))) ∧ 0<dot (Z k) (Z (o j)) := by
    have l := edge_legs D L.covering cap adj
    have far := T.owner_low _ (owns j)
    refine ⟨spoke_bound far l,Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num) (by norm_num [B18.Classification.Eighteen.Chord.q] at far;linarith)
      (by simpa only [sqDist,Z,length_sq,sqNorm,vsub] using pow_le_pow_left₀ (length_nonneg _) l 2)⟩
  have aS := spoke i saEdge
  have cS := spoke (nextOwner (tip i)) scEdge
  have leftEdge : A∈neighbors D.labels.1 B := adjacent_of_face orig ab.symm (by simp) (by simp)
  have rightEdge : C∈neighbors D.labels.1 B := adjacent_of_face orig bc (by simp) (by simp)
  have aB := (spoke i leftEdge).2
  have cB := (spoke (nextOwner (tip i)) rightEdge).2
  have self {p q : Point} (e : 0<dot p q) : 0<dot p p := by simpa [dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos e
  have ss := Geometry.Basic.SignedAngle.value_add_of_halfPlane (self aS.2) aS.2 cS.2
  have ss' := Geometry.Basic.SignedAngle.value_add_of_halfPlane aB (self aB) cB
  obtain ⟨_,l1,payA⟩ := ring_owner_step T L cap hb i
  obtain ⟨_,l2,payB⟩ := ring_owner_step T L cap hb (tip i)
  change Geometry.Basic.SignedAngle.value (Z A) (Z B)=ownerTurn D hb i at l1
  change Geometry.Basic.SignedAngle.value (Z B) (Z C)=ownerTurn D hb (tip i) at l2
  change Geometry.Basic.SignedAngle.value (Z s) (Z A)+Geometry.Basic.SignedAngle.value (Z A) (Z C)=Geometry.Basic.SignedAngle.value (Z s) (Z C) at ss
  change Geometry.Basic.SignedAngle.value (Z A) (Z B)+Geometry.Basic.SignedAngle.value (Z B) (Z C)=Geometry.Basic.SignedAngle.value (Z A) (Z C) at ss'
  have march : Geometry.Basic.SignedAngle.value (Z s) (Z C)-Geometry.Basic.SignedAngle.value (Z s) (Z A)=ownerTurn D hb i+ownerTurn D hb (tip i) := by
    linarith only [ss,ss',l1,l2]
  have jump : 2*DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length (Z B))≤58/100 := by
    have chk : (DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow ownerRange B18.Classification.Eighteen.Chord.q).check ownerRange B18.Classification.Eighteen.Chord.q=true ∧
      2*(DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow ownerRange B18.Classification.Eighteen.Chord.q).upper≤58/100 := by native_decide
    have b := (DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow ownerRange B18.Classification.Eighteen.Chord.q).sound chk.1 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.ring_owner_range T (owns (tip i)))
    have hi : 2*((DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow ownerRange B18.Classification.Eighteen.Chord.q).upper:ℝ)≤58/100 := by
      simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 chk.2
    linarith only [b,hi]
  obtain ⟨u,ua,uc,ur⟩ := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.circle (D:=D) L cap other (i:=s) (j:=A) (k:=C) (by simp) (by simp) (by simp) sa sc ac
  have positive : 0≤orient (Z s) (Z A) (Z C) := by
    rw [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.scale_sign,Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate (d C) (d s) (d A),Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate (d A) (d C) (d s)]
    exact mul_nonneg (sq_nonneg _) actual.le
  refine ⟨⟨rng,Ar,Cr,aS.1,cS.1⟩,edges_of_circle false hp positive ua uc ur,⟨?_,?_,?_⟩,?_⟩
  · intro eq
    cases eq
  · intro eq
    cases eq
  · intro _
    change 0≤Geometry.Basic.SignedAngle.value (Z s) (Z C)-Geometry.Basic.SignedAngle.value (Z s) (Z A) ∧
      Geometry.Basic.SignedAngle.value (Z s) (Z C)-Geometry.Basic.SignedAngle.value (Z s) (Z A)≤
        DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length (Z A))+DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length (Z C))+58/100
    change ownerTurn D hb i≤DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length (Z A))+DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length (Z B)) at payA
    change ownerTurn D hb (tip i)≤DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length (Z B))+DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (length (Z C)) at payB
    rw [march]
    exact ⟨add_nonneg (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1,by linarith only [payA,payB,jump]⟩
  · let f : Finset (Fin n) := {s,A,C}
    have mem : f∈D.labels.1 := other
    have eq : f=({A,C,s}:Finset (Fin n)) := by
      ext v
      simp only [f,Finset.mem_insert,Finset.mem_singleton]
      tauto
    obtain ⟨v,ab',ac',bc'⟩ := a.property.1 ⟨f,mem⟩
    have directed := positive_edge (v.trans eq) ab' ac' bc' (pos _) actual
    have fl := flux_on_edge D a T.x ac sa.symm sc.symm _ mem eq directed
    change (cost 2:ℝ)+faceFlux D a T.x f-(adv:ℝ)*(ownerTurn D hb i+ownerTurn D hb (tip i))-ownerPay (length (Z A))=_
    rw [fl]
    rw [←march]
    simp [fee,tag,ordinaryNet,physical,signed,flux,atEdge,owns i,owns (nextOwner (tip i)),non,A,C,o,Z]; ring

theorem jump_local (T : Original D Q) (s : Fin n) (non : s∉positiveOwners d)
    (genFace : triangle D hb i∈D.labels.1)
    (inFace : ({s,ownerAt D hb i,ownerAt D hb (nextOwner (tip i))}:Finset (Fin n))∈D.labels.1)
    (L : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ \ positiveOwners d)
    (a : Orientation D.labels) (pos : ∀ f,0<tripleArea d (a.val f)) :
    let o := ownerAt D hb
    let A := o i
      let C := o (nextOwner (tip i))
    let Z := scaled d
    let t := physical false (Z s) (Z A) (Z C)
    let p := decide (s∈neighbors D.labels.1 T.x)
    Inside (root .jump p p) t ∧ Edges t ∧ Extra .jump p p t ∧
      jumpNet a T hb i s=fee .jump p p t 0 0 := by
  exact ring_jump_local (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) s non genFace inFace L cap full a pos

theorem jump_price (T : Original D Q) (E : Rows D hb i) (L : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ \ positiveOwners d)
    (a : Orientation D.labels) (pos : ∀ f,0<tripleArea d (a.val f)) :
    let s := E.w 15
    let o := ownerAt D hb
    let A := o i
      let C := o (nextOwner (tip i))
    let Z := scaled d
    let t := physical false (Z s) (Z A) (Z C)
    let p := decide (s∈neighbors D.labels.1 T.x)
    Inside (root .jump p p) t ∧ Edges t ∧ Extra .jump p p t ∧
      net a T E 15=fee .jump p p t 0 0 := by
  have l : slot i 15=i := (slots i).2.2.2.2.2.2.2.1
  have r : slot i (finRotate 16 15)=nextOwner (tip i) := (slots i).2.2.2.2.2.2.2.2.1
  have mem := E.actual 15
  simp only [edge,l,r,Finset.image_insert,Finset.image_singleton] at mem
  simpa only [net,face,edge,advance,ite_true,l,r,Finset.image_insert,Finset.image_singleton,jumpNet] using
    jump_local T (E.w 15) (E.non 15) E.genuine mem L cap full a pos

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear
