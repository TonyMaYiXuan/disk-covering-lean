module

public import DiskCovering.N29.Lower.B17.FourBridgeFill
public import DiskCovering.N29.Lower.B17.FiveExit
public import DiskCovering.N29.Lower.B17.FourBridgePrice
meta import DiskCovering.N29.Lower.B17.FourBridgeFill
meta import DiskCovering.N29.Lower.B17.FiveExit
meta import DiskCovering.N29.Lower.B17.FourBridgePrice

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Exit
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim diskEdges positiveOwners rimEdges)
open Geometry.Basic (cross length length_nonneg length_sq sqNorm vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear SeventeenEleven.Ear.Compound
open Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea K11.Classification.SeventeenEleven.Domain SeventeenEleven.Domain
open K10.Classification.SeventeenTen.BridgeChain
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

def idx {m : ℕ} (i : Slot) (j : Fin m) := i+(j.val:Slot)
def cuts (i : Slot) := Finset.univ.image (idx (m:=4) i)
private theorem incl : ∀ i,Function.Injective (idx (m:=4) i) := by decide
private theorem four_sum (i : Slot) (f : Slot → ℝ) :
    (∑ k∈cuts i,f k)=f i+(f (i+1)+(f (i+2)+f (i+3))) := by
  rw [cuts,Finset.sum_image (fun j _ k _ h => incl i h)]
  simp [Fin.sum_univ_succ,idx]

private theorem turns (data : OwnerRadii D hb) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (i : Slot) :
    let z := fun j => scaled d (ownerAt D hb j)
    Geometry.Basic.SignedAngle.value (z i) (z (i+4))=∑ k∈cuts i,ownerTurn D hb k := by
  let z := fun j => scaled d (ownerAt D hb j)
  let δ := ownerTurn D hb
  have positive (j : Slot) : 0<length (z j) := by linarith only [radius_large data j]
  have step (j : Slot) : Geometry.Basic.SignedAngle.value (z j) (z (j+1))=δ j :=
    (owner_step_of_large D M cap hb (fun k => by linarith only [radius_large data k]) j).2.1
  have lim (j : Slot) : 0≤δ j ∧ δ j≤448/1000 :=
    ⟨(Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1,(DiskCovering.N29.Lower.B17.Classification.SeventeenFourChord.step D hb M cap j).2⟩
  obtain ⟨a,_,h0⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (positive i)
  have h1 := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z (i+1)) (positive i) h0
  rw [step] at h1
  have h2 := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z ((i+1)+1)) (positive (i+1)) h1
  rw [step,show (i+1)+1=(i+2) by abel] at h2
  have h3 := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z ((i+2)+1)) (positive (i+2)) h2
  rw [step,show (i+2)+1=(i+3) by abel] at h3
  have h4 := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z ((i+3)+1)) (positive (i+3)) h3
  rw [step,show (i+3)+1=(i+4) by abel] at h4
  obtain ⟨l0,u0⟩ := lim i
  obtain ⟨l1,u1⟩ := lim (i+1)
  obtain ⟨l2,u2⟩ := lim (i+2)
  obtain ⟨l3,u3⟩ := lim (i+3)
  have angle : a+δ i+δ (i+1)+δ (i+2)+δ (i+3)-a∈Set.Ioo (-Real.pi) Real.pi := by
    constructor <;> linarith only [l0,l1,l2,l3,u0,u1,u2,u3,Real.pi_gt_d2]
  have chain := Geometry.Basic.SignedAngle.value_of_polar_lifts (positive i) (positive (i+4)) h0 h4 angle
  dsimp only
  rw [four_sum]
  change Geometry.Basic.SignedAngle.value (z i) (z (i+4))=_
  linarith only [chain]

theorem impossible (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n≤29)
    {x y : Fin n} (xo : x∉positiveOwners d) (yo : y∉positiveOwners d) (xy : x≠y)
    {i : Slot} (fit : Fits (ownerSlots D hb x) i 4)
    (actual : sideFaces D.labels.1 (positiveOwners d) x=(sides (ownerSlots D hb x)).image (siteFace D hb x))
    (left : ({x,y,ownerAt D hb i}:Finset (Fin n))∈D.labels.1)
    (right : ({x,y,ownerAt D hb (finish i 4)}:Finset (Fin n))∈D.labels.1) : False := by
  let o := ownerAt D hb
  let z := fun j => scaled d (o j)
  let X := scaled d y
  let δ := ownerTurn D hb
  let θ := ∑ j∈cuts i,δ j
  let v := fun a b : Point => cross a b/2
  let J := Finset.univ \ cuts i
  let h := fun k : Slot => SeventeenEleven.Ear.Compound.Price.bond (length (z k))
  let rebate := fun k : Slot => (if k=i+4 then h (i+4) else 0)+(if k=i-1 then h i else 0)
  let lab : DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.V↪Fin n := ⟨DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.label o x y i,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.label_inj D hb xo yo xy i⟩
  let p := DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.path lab
  let c := DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.code D hb x i
  have rep := DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.valid D fit
  have faces (f) (fm : f∈DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.faces c) : f.image lab∈D.labels.1 := DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.real D fit actual left right f fm
  have rim (j : Slot) : (o j,o (j+1))∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have own (j : Slot) : o j∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have oeq (k : DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.I) : lab (DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.owner k)=o (DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.slot i k) := by simp [lab,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.label,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.owner,k.isLt]
  have border (e : Finset DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.V) (er : e∈DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.rimSides) : e.image lab∈rimEdges D.labels.2 := by
    obtain ⟨_,k,small,rfl⟩ := DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.lookup.2.2.1 e er
    have shift := (by decide : ∀ i : Slot,∀ k : DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.I,k.val<4 → DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.slot i (k+1)=nextOwner (DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.slot i k)) i k small
    simpa only [Finset.image_insert,Finset.image_singleton,oeq,shift] using rim_edge D hb (DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.slot i k)
  have fill := D.incidences.recurs.filled_labels (by omega : 2≤(positiveOwners d).card)
  have edge (j : Fin 6) : SeventeenEleven.Ear.Compound.Quadrilateral.side p j∈diskEdges D.labels.1 := by
    obtain ⟨f,fm,sub⟩ := (by native_decide : ∀ c : Finset DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.I,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.allowed c → ∀ j,∃ f∈DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.faces c,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.cutSide j⊆f) c rep j
    rw [DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.path_side]
    apply Finset.mem_biUnion.mpr
    refine ⟨_,faces f fm,Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image sub,?_⟩⟩
    rw [Finset.card_image_of_injective _ lab.injective]
    simp [DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.cutSide,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.lookup.1.ne ((by decide : ∀ j : Fin 6,j≠j+1) j)]
  have initial : SeventeenEleven.Ear.Compound.Quadrilateral.directed p 0∈D.labels.2 := by
    simpa [p,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.path,SeventeenEleven.Ear.Compound.Quadrilateral.directed,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.cycle,lab,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.label,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.slot] using rim i
  obtain ⟨a,pos⟩ := D.incidences.recurs.original_orientation M
  obtain ⟨U,sub,six,area⟩ := SeventeenEleven.Ear.Compound.Quadrilateral.area a d p edge initial fill.unique
    (fun f h => (D.incidences.faces f h).1) (Or.inr (Or.inl rfl)) 6
    (fun rows _ parity => DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.six D rep lab faces border rows parity)
  have data := owner_radii D hb M coarse cap
  have nonneg (j : Slot) : 0≤δ j := (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have leg {j : Slot} (face : ({x,y,o j}:Finset (Fin n))∈D.labels.1) : sqDist X (z j)≤4 := by
    have ne : y≠o j := fun eq => yo (eq.symm ▸ own j)
    have rail := edge_legs D M.covering cap (adjacent_of_face face ne (by simp) (by simp))
    have sq := pow_le_pow_left₀ (length_nonneg _) rail 2
    simpa only [length_sq,sqDist,sqNorm,vsub,X,z,o,show (2:ℝ)^2=4 by norm_num] using sq
  have L := leg left
  have R : sqDist X (z (i+4))≤4 := leg right
  have angle := turns data M cap i
  have gn : 0≤θ := Finset.sum_nonneg (fun k _ => nonneg k)
  have gu := DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.bounded_angle angle gn (data i).1 (data (i+4)).1 L R
  have debit := DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Price.physical angle gn gu (data i) (data (i+4)) L R
  change (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*θ≤v (z i) (z (i+4))-orient X (z i) (z (i+4))/2+
    h i+h (i+4)+(DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Price.debit:ℝ) at debit
  have jc : J.card=13 := by
    have sz : (cuts i).card=4 := by simp [cuts,Finset.card_image_of_injective _ (incl i)]
    have all := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cuts i))
    change J.card+(cuts i).card=17 at all;omega
  have indices := (by decide : ∀ i : Slot,i+4∉cuts i ∧ i-1∉cuts i ∧ i+4≠i-1) i
  have cost (k : Slot) : (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*δ k+SeventeenEleven.Ear.Compound.Price.charge false+rebate k≤v (z k) (z (k+1)) := by
    obtain ⟨cross',_,bound⟩ := owner_step_of_large D M cap hb (fun j => by linarith only [radius_large data j]) k
    change 0≤cross (z k) (z (k+1)) at cross'
    change δ k≤SeventeenEleven.Ear.Compound.Price.turnLimit false (length (z k))+
      SeventeenEleven.Ear.Compound.Price.turnLimit false (length (z (k+1))) at bound
    have e := SeventeenEleven.Ear.Compound.Price.edge (jump:=false) (data k) (data (k+1)) (nonneg k) bound
    have rev := SeventeenEleven.Ear.Compound.Price.edge (jump:=false) (data (k+1)) (data k) (nonneg k) (by simpa only [add_comm] using bound)
    have first : (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*δ k+SeventeenEleven.Ear.Compound.Price.charge false≤length (z k)*length (z (k+1))/2*Real.sin (δ k)-h k := e
    have second : (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*δ k+SeventeenEleven.Ear.Compound.Price.charge false≤length (z k)*length (z (k+1))/2*Real.sin (δ k)-h (k+1) := by
      rw [mul_comm (length (z k))];exact rev
    change _≤cross (z k) (z (k+1))/2
    rw [Geometry.Basic.VectorAngle.cross_eq_of_nonneg cross']
    change _≤length (z k)*length (z (k+1))*Real.sin (δ k)/2
    by_cases near : k=i+4
    · have no : k≠i-1 := fun e => indices.2.2 (near.symm.trans e)
      simp only [rebate,ite_eq_left near,ite_eq_right no,add_zero]
      rw [←near] at ⊢
      nlinarith only [first]
    by_cases far : k=i-1
    · have end' : k+1=i := by rw [far];abel
      simp only [rebate,ite_eq_right near,ite_eq_left far,zero_add]
      rw [end'] at second ⊢
      nlinarith only [second]
    · have hn : 0≤h k := le_max_left _ _
      simp only [rebate,ite_eq_right near,ite_eq_right far,add_zero]
      nlinarith only [first,hn]
  have kept := Finset.sum_le_sum (s:=J) (fun k _ => cost k)
  have first : i+4∈J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,indices.1⟩
  have last : i-1∈J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,indices.2.1⟩
  have sumsB : (∑ k∈J,rebate k)=h (i+4)+h i := by simp [rebate,Finset.sum_add_distrib,first,last]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sumsB,Finset.sum_const,jc,nsmul_eq_mul,Nat.cast_ofNat] at kept
  have sums := Finset.sum_sdiff (f:=δ) (Finset.subset_univ (cuts i))
  have wind := mul_le_mul_of_nonneg_left (border_turn D hb M) (show 0≤(SeventeenEleven.Ear.Compound.Price.rate:ℝ) by norm_num [SeventeenEleven.Ear.Compound.Price.rate])
  change (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*(2*Real.pi)≤(SeventeenEleven.Ear.Compound.Price.rate:ℝ)*(∑ j,δ j) at wind
  change (∑ j∈J,δ j)+θ=∑ j,δ j at sums
  rw [←sums,mul_add] at wind
  have rows : (∑ f∈U,DiskCovering.N29.Lower.Classification.OriginalArea.area a d f)=(∑ j∈cuts i,v (z j) (z (j+1)))+
      v (z (i+4)) X+v X (z i) := by
    rw [area,four_sum]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    have e1 : i+1+1=i+2 := by abel
    have e2 : i+2+1=i+3 := by abel
    have e3 : i+3+1=i+4 := by abel
    simp [p,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.path,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.cycle,lab,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.label,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch.slot,e1,e2,e3,v,z,X,DiskCovering.N29.Lower.Classification.OriginalArea.p,scaled,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,B18.Classification.Eighteen.Chord.q]
    ring
  let F := D.labels.1
  have size := D.incidences.face_count
  have nz := Finset.card_sdiff_add_card_eq_card sub
  change F.card+(positiveOwners d).card+2=2*n at size
  change (F\U).card+U.card=F.card at nz
  have small : ((F\U).card:ℝ)≤33 := by exact_mod_cast (show (F\U).card≤33 by omega)
  have top := Finset.sum_le_sum (s:=F\U) (fun f hf =>
    DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap a pos M cap (Finset.mem_sdiff.mp hf).1)
  simp only [Finset.sum_const,nsmul_eq_mul] at top
  have total := Finset.sum_sdiff (f:=DiskCovering.N29.Lower.Classification.OriginalArea.area a d) sub
  rw [DiskCovering.N29.Lower.Classification.OriginalArea.stokes] at total
  let V := fun e : Fin n×Fin n => v (scaled d e.1) (scaled d e.2)
  have rimArea : (∑ k,v (z k) (z (k+1)))=∑ e∈D.labels.2,V e := by
    rw [(rim17 D hb).2.2,Finset.sum_image]
    · rfl
    · intro j _ k _ eq;exact (rim17 D hb).1 (congrArg Prod.fst eq)
  change (∑ f∈F\U,DiskCovering.N29.Lower.Classification.OriginalArea.area a d f)+(∑ f∈U,DiskCovering.N29.Lower.Classification.OriginalArea.area a d f)=∑ e∈D.labels.2,V e at total
  rw [←rimArea,rows] at total
  have rest := Finset.sum_sdiff (f:=fun k => v (z k) (z (k+1))) (Finset.subset_univ (cuts i))
  change (∑ k∈J,v (z k) (z (k+1)))+(∑ k∈cuts i,v (z k) (z (k+1)))=∑ k,v (z k) (z (k+1)) at rest
  rw [←rest] at total
  have shoelace : v (z i) (z (i+4))+v (z (i+4)) X+v X (z i)=orient X (z i) (z (i+4))/2 := by
    dsimp [v,orient,cross,vsub];ring
  norm_num [SeventeenEleven.Ear.Compound.Price.rate,SeventeenEleven.Ear.Compound.Price.charge,DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Price.debit] at wind kept debit
  linarith only [wind,kept,debit,small,top,total,shoelace,Real.pi_gt_d6]

def ShortChart (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) : Prop :=
  let s := ownerSlots D hb z
  ∃ a : Slot,∃ t : Fin 6,t.val≤3 ∧ Fits s a t ∧
    sideFaces D.labels.1 (positiveOwners d) z=(sides s).image (siteFace D hb z) ∧
    ({z,p,ownerAt D hb a}:Finset (Fin n))∈D.labels.1 ∧
    ({z,p,ownerAt D hb (finish a t)}:Finset (Fin n))∈D.labels.1

theorem shorten (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n≤29)
    {z p : Fin n} (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (zp : z≠p)
    (C : DiskCovering.N29.Lower.B17.Classification.SeventeenFiveExit.ShortChart D hb z p) : ShortChart D hb z p := by
  obtain ⟨a,t,lim,fits,actual,left,right⟩ := C
  refine ⟨a,t,?_,fits,actual,left,right⟩
  by_contra! high
  have eq : t=4 := Fin.ext (by change t.val=4;omega)
  subst t
  exact impossible D hb M coarse cap hn zo po zp fits actual left right

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Exit
