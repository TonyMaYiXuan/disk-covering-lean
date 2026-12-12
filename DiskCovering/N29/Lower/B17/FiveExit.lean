module

public import DiskCovering.N29.Lower.B17.ThreeChord
public import DiskCovering.N29.Lower.B17.K10.BridgeChain
public import DiskCovering.N29.Lower.B17.FivePrice

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenFiveExit
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim diskEdges positiveOwners)
open Geometry.Basic (cross length length_nonneg length_sq sqNorm vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear SeventeenEleven.Ear.Compound
open Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea K11.Classification.SeventeenEleven.Domain SeventeenEleven.Domain
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

def idx {m : ℕ} (i : Slot) (j : Fin m) := i+(j.val:Slot)
def cuts (i : Slot) := Finset.univ.image (idx (m:=5) i)
private theorem incl : ∀ i,Function.Injective (idx (m:=5) i) := by decide
private theorem five_sum (i : Slot) (f : Slot → ℝ) :
    (∑ k∈cuts i,f k)=f i+(f (i+1)+(f (i+2)+(f (i+3)+f (i+4)))) := by
  rw [cuts,Finset.sum_image (fun j _ k _ h => incl i h)]
  simp [Fin.sum_univ_succ,idx]

private theorem turns (data : OwnerRadii D hb) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (i : Slot) :
    let z := fun j => scaled d (ownerAt D hb j)
    Geometry.Basic.SignedAngle.value (z i) (z (i+5))=∑ k∈cuts i,ownerTurn D hb k := by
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
  have h5 := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z ((i+4)+1)) (positive (i+4)) h4
  rw [step,show (i+4)+1=(i+5) by abel] at h5
  obtain ⟨l0,u0⟩ := lim i
  obtain ⟨l1,u1⟩ := lim (i+1)
  obtain ⟨l2,u2⟩ := lim (i+2)
  obtain ⟨l3,u3⟩ := lim (i+3)
  obtain ⟨l4,u4⟩ := lim (i+4)
  have angle : a+δ i+δ (i+1)+δ (i+2)+δ (i+3)+δ (i+4)-a∈Set.Ioo (-Real.pi) Real.pi := by
    constructor <;> linarith only [l0,l1,l2,l3,l4,u0,u1,u2,u3,u4,Real.pi_gt_d2]
  have chain := Geometry.Basic.SignedAngle.value_of_polar_lifts (positive i) (positive (i+5)) h0 h5 angle
  dsimp only
  rw [five_sum]
  change Geometry.Basic.SignedAngle.value (z i) (z (i+5))=_
  linarith only [chain]

private def site (o : Slot→Fin n) (z : Fin n) (i : Slot) (j : Fin 7) :=
  if j.val<6 then o (idx i j) else z
private theorem distinct (o : Slot→Fin n) (inj : Function.Injective o) (z : Fin n)
    (out : ∀ i,o i≠z) (i : Slot) : Function.Injective (site o z i) := by
  intro j k eq
  by_cases a : j.val<6 <;> by_cases b : k.val<6
  · have v : idx i j=idx i k := inj (by simpa [site,a,b] using eq)
    exact (by decide : ∀ i : Slot,Function.Injective (idx (m:=7) i)) i v
  · exact (out _ (by simpa [site,a,b] using eq)).elim
  · exact (out _ (by simpa [site,a,b] using eq.symm)).elim
  · apply Fin.ext;have := j.isLt;have := k.isLt;omega

/-- Five successive original rim steps cannot have both terminal owners
in the radius-two neighbor disk about one nonowner. This includes every
one- and two-ear version of a five-step bridge star. -/
theorem impossible (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n≤29)
    (x : Fin n) (out : x∉positiveOwners d) (i : Slot)
    (left : ownerAt D hb i∈neighbors D.labels.1 x) (right : ownerAt D hb (i+5)∈neighbors D.labels.1 x) : False := by
  let o := ownerAt D hb
  let z := fun j => scaled d (o j)
  let X := scaled d x
  let δ := ownerTurn D hb
  let θ := ∑ j∈cuts i,δ j
  let v := fun a b : Point => cross a b/2
  let J := Finset.univ \ cuts i
  have own (j : Slot) : o j∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  let p : Fin 7↪Fin n := ⟨site o x i,distinct o (rim17 D hb).1 x (fun j e => out (e ▸ own j)) i⟩
  have fill := D.incidences.recurs.filled_labels (by omega : 2≤(positiveOwners d).card)
  have rim (j : Slot) : (o j,o (j+1))∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have next (j : Slot) : ({o j,o (j+1)}:Finset (Fin n))∈diskEdges D.labels.1 :=
    fill.rim_subset (Finset.mem_image_of_mem (fun e : Fin n×Fin n => ({e.1,e.2}:Finset (Fin n))) (rim j))
  have p0 : p 0=o i := by simp [p,site,idx]
  have p5 : p 5=o (i+5) := by simp [p,site,idx]
  have p6 : p 6=x := by simp [p,site]
  have sides (j : Fin 7) : SeventeenEleven.Ear.Compound.Quadrilateral.side p j∈diskEdges D.labels.1 := by
    rw [SeventeenEleven.Ear.Compound.Quadrilateral.side_eq]
    change ({p j,p (j+1)}:Finset (Fin n))∈_
    by_cases small : j.val<5
    · have step := (by decide : ∀ i : Slot,∀ j : Fin 7,j.val<5 →
          (j+1).val<6 ∧ idx i (j+1)=idx i j+1) i j small
      simpa [p,site,show j.val<6 by omega,step.1,step.2] using next (idx i j)
    · have cases' : j=5 ∨ j=6 := by
        have := j.isLt
        by_cases eq : j.val=5
        · exact Or.inl (Fin.ext eq)
        · exact Or.inr (Fin.ext (by change j.val=6;omega))
      rcases cases' with rfl|rfl
      · change ({p 5,p 6}:Finset (Fin n))∈_
        rw [p5,p6];exact mem_neighbors.mp (neighbor_symm right)
      · change ({p 6,p 0}:Finset (Fin n))∈_
        rw [p6,p0];exact mem_neighbors.mp left
  have rim0 : SeventeenEleven.Ear.Compound.Quadrilateral.directed p 0∈D.labels.2 := by simpa [SeventeenEleven.Ear.Compound.Quadrilateral.directed,p,site,idx] using rim i
  obtain ⟨a,pos⟩ := D.incidences.recurs.original_orientation M
  obtain ⟨U,sub,card,area⟩ := SeventeenEleven.Ear.Compound.Quadrilateral.area a d p sides rim0 fill.unique
    (fun f h => (D.incidences.faces f h).1) (Or.inr (Or.inr rfl)) 4 (fun _ sz _ => sz)
  have four : 4≤U.card := card
  have data := owner_radii D hb M coarse cap
  have rng (j : Slot) : (DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.r0:ℝ)≤length (z j) := (data j).1
  have nonneg (j : Slot) : 0≤δ j := (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have leg (j : Slot) (near : o j∈neighbors D.labels.1 x) : sqDist X (z j)≤4 := by
    have rail := edge_legs D M.covering cap near
    have sq := pow_le_pow_left₀ (length_nonneg _) rail 2
    simpa only [length_sq,sqDist,sqNorm,vsub,X,z,o,show (2:ℝ)^2=4 by norm_num] using sq
  have debit := DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.physical (x:=X) (turns data M cap i)
    (Finset.sum_nonneg (fun k _ => nonneg k)) (rng i) (rng (i+5)) (leg i left) (leg (i+5) right)
  change (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*θ≤v (z i) (z (i+5))-orient X (z i) (z (i+5))/2+(DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.debit:ℝ) at debit
  have cost (j : Slot) : (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*δ j+(SeventeenEleven.Ear.Compound.Price.charge false:ℝ)≤v (z j) (z (j+1)) := by
    obtain ⟨co,_,bound⟩ := owner_step_of_large D M cap hb (fun k => by linarith only [radius_large data k]) j
    have base := SeventeenEleven.Ear.Compound.Price.edge (jump:=false) (data j) (data (j+1)) (nonneg j) bound
    change _≤length (z j)*length (z (j+1))/2*Real.sin (δ j)-SeventeenEleven.Ear.Compound.Price.bond (length (z j)) at base
    change _≤cross (z j) (z (j+1))/2
    change 0≤cross (z j) (z (j+1)) at co
    rw [Geometry.Basic.VectorAngle.cross_eq_of_nonneg co]
    change _≤length (z j)*length (z (j+1))*Real.sin (δ j)/2
    have bond : 0≤SeventeenEleven.Ear.Compound.Price.bond (length (z j)) := le_max_left _ _
    linarith only [base,bond]
  have kept := Finset.sum_le_sum (s:=J) (fun j _ => cost j)
  have jc : J.card=12 := by
    have sz : (cuts i).card=5 := by simp [cuts,Finset.card_image_of_injective _ (incl i)]
    have all := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cuts i))
    change J.card+(cuts i).card=17 at all;omega
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,jc,Nat.cast_ofNat] at kept
  have sums := Finset.sum_sdiff (f:=δ) (Finset.subset_univ (cuts i))
  have wind := mul_le_mul_of_nonneg_left (border_turn D hb M) (show 0≤(SeventeenEleven.Ear.Compound.Price.rate:ℝ) by norm_num [SeventeenEleven.Ear.Compound.Price.rate])
  change (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*(2*Real.pi)≤(SeventeenEleven.Ear.Compound.Price.rate:ℝ)*(∑ j,δ j) at wind
  change (∑ j∈J,δ j)+θ=∑ j,δ j at sums
  rw [←sums,mul_add] at wind
  have rows : (∑ f∈U,DiskCovering.N29.Lower.Classification.OriginalArea.area a d f)=(∑ j∈cuts i,v (z j) (z (j+1)))+
      v (z (i+5)) X+v X (z i) := by
    rw [area,five_sum]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    have e1 : i+1+1=i+2 := by abel
    have e2 : i+2+1=i+3 := by abel
    have e3 : i+3+1=i+4 := by abel
    have e4 : i+4+1=i+5 := by abel
    simp [p,site,idx,e1,e2,e3,e4,v,z,X,DiskCovering.N29.Lower.Classification.OriginalArea.p,scaled,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,B18.Classification.Eighteen.Chord.q]
    ring
  let F := D.labels.1
  have size := D.incidences.face_count
  have nz := Finset.card_sdiff_add_card_eq_card sub
  change F.card+(positiveOwners d).card+2=2*n at size
  change (F\U).card+U.card=F.card at nz
  have small : ((F\U).card:ℝ)≤35 := by exact_mod_cast (show (F\U).card≤35 by omega)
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
  have shoelace : v (z i) (z (i+5))+v (z (i+5)) X+v X (z i)=orient X (z i) (z (i+5))/2 := by
    dsimp [v,orient,cross,vsub];ring
  norm_num [SeventeenEleven.Ear.Compound.Price.rate,SeventeenEleven.Ear.Compound.Price.charge,DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.debit] at wind kept debit
  linarith only [wind,kept,debit,small,top,total,shoelace,Real.pi_gt_d6]

open K10.Classification.SeventeenTen.BridgeChain

def ShortChart (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) : Prop :=
  let s := ownerSlots D hb z
  ∃ a : Slot,∃ t : Fin 6,t.val≤4 ∧ Fits s a t ∧
    sideFaces D.labels.1 (positiveOwners d) z=(sides s).image (siteFace D hb z) ∧
    ({z,p,ownerAt D hb a}:Finset (Fin n))∈D.labels.1 ∧
    ({z,p,ownerAt D hb (finish a t)}:Finset (Fin n))∈D.labels.1

theorem shorten (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n≤29)
    {z p : Fin n} (out : z∉positiveOwners d) (C : Chart D hb z p) : ShortChart D hb z p := by
  obtain ⟨a,t,fits,actual,left,right⟩ := C
  refine ⟨a,t,?_,fits,actual,left,right⟩
  by_contra! large
  have eq : t=5 := Fin.ext (by change t.val=5;have := t.isLt;omega)
  subst t
  have lo := (Finset.mem_filter.mp fits.2.1).2
  have hi := (Finset.mem_filter.mp fits.2.2.1).2
  exact impossible D hb M coarse cap hn z out a lo hi

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenFiveExit
