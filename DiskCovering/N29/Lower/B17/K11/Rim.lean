module

public import DiskCovering.N29.Lower.B17.K11.NoEar
public import DiskCovering.N29.Lower.Classification.OriginalRimOrientation

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open DiskCovering.N29.Lower.B17.Classification.SeventeenEleven (MarkedRing)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim cover_radius_pos cycleNext positiveOwners tripleEdges)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ}
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem edge_legs (D : PhysicalDiagram d mark r) (h : covers n d r) (hu : r≤(Root.cap:ℝ))
    {s o : Fin n} (edge : o∈neighbors D.labels.1 s) :
    length (vsub (scaled d s) (scaled d o))≤2 := by
  have rpos := cover_radius_pos h
  have z := (lt_div_iff₀ rpos).mp (B18.Classification.Eighteen.Chord.scaled_target rpos hu)
  have pos : 0≤(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [B18.Classification.Eighteen.Chord.q]
  have eq : vsub (scaled d s) (scaled d o)=vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (vsub (d s) (d o)) := by
    ext <;> dsimp [scaled,vsmul,vsub] <;> ring
  rw [eq,length_vsmul_nonneg _ _ pos]
  nlinarith only [mul_le_mul_of_nonneg_left (edge_length D h edge) pos,z]

theorem flux_on_edge (D : PhysicalDiagram d mark r) (a : Orientation D.labels) (x : Fin n)
    {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k) (F : Finset (Fin n))
    (mem : F∈D.labels.1) (eq : F={i,j,k})
    (edge : (i,j)∈tripleEdges (a.val ⟨F,mem⟩)) :
    faceFlux D a x F=flux d D.labels.1 x (i,j)+flux d D.labels.1 x (j,k)+flux d D.labels.1 x (k,i) := by
  let t := a.val ⟨F,mem⟩
  obtain ⟨v,ab,ac,bc⟩ := a.property.1 ⟨F,mem⟩
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))=F at v
  have mk : k∈({t.1,t.2.1,t.2.2}:Finset (Fin n)) := by rw [v,eq];simp
  change (i,j)∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)) at edge
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at edge mk
  rw [faceFlux,dite_eq_left mem]
  change (∑ e∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)),_)=_
  rcases edge with ⟨ea,eb⟩|⟨ea,eb⟩|⟨ea,eb⟩
  · have ec : k=t.2.2 := by grind
    rw [←ea,←eb,←ec]; simp [ij,ik,jk,add_assoc]
  · have ec : k=t.1 := by grind
    rw [←ea,←eb,←ec]; simp [ij,ik,jk,Ne.symm ik,Ne.symm jk,add_comm,add_assoc]
  · have ec : k=t.2.1 := by grind
    rw [←ea,←eb,←ec]; simp [ij,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk,add_comm,add_left_comm,add_assoc]

def parameters (s j k : Fin n) (d : Fin n→Point) :=
  (length (scaled d s),length (scaled d j),length (scaled d k),Geometry.Basic.SignedAngle.value (scaled d s) (scaled d j),
    Geometry.Basic.SignedAngle.value (scaled d s) (scaled d k))

def atProbe (s j k : Fin n) (d : Fin n→Point) : Prop :=
  let (h,u,v,a,b) := parameters s j k d
  Contains ordinaryProbe.hold h ∧ Contains ordinaryProbe.old u ∧ Contains ordinaryProbe.new v ∧
    Contains ordinaryProbe.angleOld a ∧ Contains ordinaryProbe.angleNew b

theorem ring_rim_price (D : PhysicalDiagram d mark r) (a : Orientation D.labels) (T : MarkedRing D Q k)
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=17)
    (w : Slot→Fin n) (i : Slot) (non : w i∉positiveOwners d) (mem : rimTriple D hb w i∈D.labels.1) :
    let j := ownerAt D hb i
    let k := ownerAt D hb (nextOwner i)
    let (h,u,v,l,t) := parameters (w i) j k d
    ringRimNet a T hb w i=ordinaryNet (decide (w i∈neighbors D.labels.1 T.x)) h u v l t := by
  let j := ownerAt D hb i
  let k := ownerAt D hb (nextOwner i)
  let s := w i
  let o := ownerAt D hb
  let Z := scaled d
  have no : s∉positiveOwners d := non
  have om (t : Slot) : o t∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have jo := om i
  have ko := om (nextOwner i)
  change j∈positiveOwners d at jo
  change k∈positiveOwners d at ko
  have jk : j≠k := (rim17 D hb).1.ne ((show ∀ i : Slot,i≠nextOwner i by decide) i)
  have sj : s≠j := fun e => no (e ▸ jo)
  have sk : s≠k := fun e => no (e ▸ ko)
  have three : rimTriple D hb w i=({j,k,s}:Finset (Fin n)) := by
    change ({s,j,k}:Finset (Fin n)) = _
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have all := (rim17 D hb).2.2
  have border : (j,k)∈D.labels.2 := all.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have dir : (j,k)∈tripleEdges (a.val ⟨rimTriple D hb w i,mem⟩) := by
    have directed := rim_directed a jk border (three ▸ mem)
    have same : (⟨rimTriple D hb w i,mem⟩ : ↥D.labels.1) =
        ⟨{j,k,s},three ▸ mem⟩ := Subtype.ext three
    rwa [same]
  have f := flux_on_edge D a T.x jk sj.symm sk.symm _ mem three dir
  have delta (t : Fin n) (owns : t∈positiveOwners d) (inF : t∈rimTriple D hb w i) : 0<dot (Z s) (Z t) := by
    have far := T.owner_low t owns
    have st : s≠t := fun e => no (e ▸ owns)
    have edge := adjacent_of_face mem st (by simp [rimTriple,s]) inF
    have legs := edge_legs D L.covering hu edge
    apply Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num)
    · norm_num [B18.Classification.Eighteen.Chord.q] at far; linarith
    · simpa only [sqDist,sqNorm,vsub,length_sq,Z] using pow_le_pow_left₀ (length_nonneg _) legs 2
  have dj := delta _ jo (by rw [three];simp)
  have dk := delta _ ko (by rw [three];simp)
  have self : 0<dot (Z s) (Z s) := by
    simpa only [dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos dj
  have transfer {m : ℕ} (h : m=17) (i : Slot) : cycleNext (finCongr h.symm i)=finCongr h.symm (nextOwner i) := by
    subst m; exact (show ∀ i : Slot,cycleNext i=nextOwner i by decide) i
  have raw := DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross L D.arcs
    (i:=finCongr hb.symm i) (show D.owner (finCongr hb.symm i)≠D.owner (cycleNext (finCongr hb.symm i)) by
      rwa [transfer hb i])
  rw [transfer hb i] at raw
  change 0<cross (d j) (d k) at raw
  have sign : 0≤cross (Z j) (Z k) := by
    have eq : cross (Z j) (Z k)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*cross (d j) (d k) := by dsimp [Z,scaled,vsmul,cross];ring
    rw [eq];exact mul_nonneg (sq_nonneg _) raw.le
  have diff := Geometry.Basic.SignedAngle.value_add_of_halfPlane self dj dk
  rw [show Geometry.Basic.SignedAngle.value (Z j) (Z k)=Geometry.Basic.VectorAngle.angle (Z j) (Z k) from ite_eq_left sign] at diff
  have march : ownerTurn D hb i=Geometry.Basic.SignedAngle.value (Z s) (Z k)-Geometry.Basic.SignedAngle.value (Z s) (Z j) := by
    change Geometry.Basic.VectorAngle.angle (Z j) (Z k)=_
    linarith only [diff]
  change (cost 0:ℝ)+faceFlux D a T.x (rimTriple D hb w i)-(adv:ℝ)*ownerTurn D hb i-ownerPay (length (Z j))=_
  rw [f,march]
  simp only [flux,jo,ko,no,not_true_eq_false,not_false_eq_true,and_false,and_true,
    ite_true,ite_false] 
  dsimp [ordinaryNet,parameters,atEdge,Z,j,k,s];ring

theorem rim_price (D : PhysicalDiagram d mark r) (a : Orientation D.labels) (T : Original D Q)
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=17)
    (w : Slot→Fin n) (i : Slot) (non : w i∉positiveOwners d) (mem : rimTriple D hb w i∈D.labels.1) :
    let j := ownerAt D hb i
    let k := ownerAt D hb (nextOwner i)
    let (h,u,v,l,t) := parameters (w i) j k d
    rimNet a T hb w i=ordinaryNet (decide (w i∈neighbors D.labels.1 T.x)) h u v l t := by
  exact ring_rim_price D a (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) L hu hb w i non mem

theorem rim_probe (D : PhysicalDiagram d mark r) (a : Orientation D.labels) (T : Original D Q)
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=17)
    (w : Slot→Fin n) (i : Slot) (non : w i∉positiveOwners d) (mem : rimTriple D hb w i∈D.labels.1)
    (unmarked : w i∉neighbors D.labels.1 T.x)
    (hit : atProbe (w i) (ownerAt D hb i) (ownerAt D hb (nextOwner i)) d) :
    (47/100:ℝ)≤rimNet a T hb w i := by
  rw [rim_price D a T L hu hb w i non mem]
  simp only [show decide (w i∈neighbors D.labels.1 T.x)=false by simp [unmarked]]
  exact ordinary_probe hit.1 hit.2.1 hit.2.2.1 hit.2.2.2.1 hit.2.2.2.2

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
