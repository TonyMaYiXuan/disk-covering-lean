module

public import DiskCovering.N29.Lower.B16.Leaf.SurgeryGeometry
meta import DiskCovering.N29.Lower.B16.Leaf.SurgeryGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open Residual.Bridge.Receiver.BridgeLeaf (sideFaces)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1}
variable {x y : Fin n}

def sites (E : SmallFan D Q hb P x y) := innerPairs (window E.start E.width.val)
def remains (D : PhysicalDiagram d m r) (x : Fin n) := D.labels.1.filter (fun f=>x∉f)
def flux (d : Fin n→Point) (a b : Fin n) := cross (scaled d a) (scaled d b)/2
def rimFlux (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16) (i : Slot) :=
  flux d (ownerAt D hb i) (ownerAt D hb (i+1))

private theorem positions : ∀ (i:Slot) (v:Fin 6),(innerPairs (window i v.val)).card=v.val := by native_decide
private theorem pathTwo : ∀ (i:Slot),innerPairs (window i 2)={i,i+1} := by decide
private theorem pathThree : ∀ (i:Slot),innerPairs (window i 3)={i,i+1,i+2} := by decide

theorem cancel (E : SmallFan D Q hb P x y) (f : Slot→ℝ) :
    ∑ j∈sites E,(f (j+1)-f j)=f (finish E.start E.width)-f E.start := by
  let i:=E.start
  have ne:=(by decide : ∀ i:Slot,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2 ∧ i+1+1=i+2 ∧ i+2+1=i+3) i
  change (∑ j∈innerPairs (window i E.width.val),(f (j+1)-f j))=_
  rcases E.small with h|h
  · have fin : finish i E.width=i+2 := by apply congrArg (i+·);apply Fin.ext;exact h
    rw [h,pathTwo,Finset.sum_insert (by simp [ne.1]),Finset.sum_singleton,ne.2.2.2.1,fin];ring
  · have fin : finish i E.width=i+3 := by apply congrArg (i+·);apply Fin.ext;exact h
    rw [h,pathThree,Finset.sum_insert (by simp [ne.1,ne.2.1]),Finset.sum_insert (by simp [ne.2.2.1]),Finset.sum_singleton,ne.2.2.2.1,ne.2.2.2.2,fin];ring

theorem sides (E : SmallFan D Q hb P x y) (xo : x∉positiveOwners d) :
    (sites E).image (DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.row D hb x)=sideFaces D.labels.1 (positiveOwners d) x ∧ Function.Injective (DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.row D hb x) := by
  let o:=ownerAt D hb;let f:=DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.row D hb x
  let key:=fun i:Slot=>({i,i+1}:Finset Slot)
  have own (s:Slot) : o s∈positiveOwners d := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ s)
  have id (s:Slot) : (f s).erase x=(key s).image o := by
    ext a
    simp [f,DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.row,key,o,Finset.mem_erase]; grind
  have keys : Function.Injective key := by decide
  have inj : Function.Injective f := by
    intro a b h;apply keys;apply Finset.image_injective (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1
    exact (id a).symm.trans ((congrArg (fun F:Finset (Fin n)=>F.erase x) h).trans (id b))
  refine ⟨Finset.eq_of_subset_of_card_le ?_ ?_,inj⟩
  · intro v hit;obtain ⟨s,ss,rfl⟩:=Finset.mem_image.mp hit
    have w:=(E.apex s).mpr ss
    have row:=E.original.actual s
    have eq : rimTriple D hb E.original.w s=f s := by unfold rimTriple;rw [w];ext u;simp [f,DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.row,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner,or_comm,or_left_comm]
    have actual : f s∈D.labels.1 := by rw [←eq]; exact row
    refine Finset.mem_filter.mpr ⟨actual,by simp [DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.row],?_⟩
    intro b h;rw [id] at h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;exact own j
  · rw [Finset.card_image_of_injective _ inj,E.side_count]
    exact (positions _ _).ge

structure Ledger (E : SmallFan D Q hb P x y) : Prop where
  endpoints : ({x,y,heads E}:Finset (Fin n))∈D.labels.1 ∧ ({x,y,tail E}:Finset (Fin n))∈D.labels.1
  metric : B17.Bridge.Classification.SeventeenBridgeCorner.Metric (scaled d y) (scaled d (heads E)) (scaled d x) (scaled d (tail E))
  count : (remains D x).card+E.width.val+2=D.labels.1.card
  stokes : ∀ T:Orientation D.labels,(∀ u,0<tripleArea d (T.val u)) →
    (∑ f∈remains D x,area T d f)=(∑ j∈Finset.univ\sites E,rimFlux D hb j)+flux d (heads E) (tail E)-
      orient (scaled d y) (scaled d (heads E)) (scaled d (tail E))/2
  angles : (∑ j∈sites E,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.row D hb x j) x)=
    B17.Bridge.Classification.SeventeenBridgeCorner.omega (scaled d y) (scaled d (heads E)) (scaled d x) (scaled d (tail E))+
      DiskCovering.N29.Lower.Classification.OriginalAngles.corner d {x,y,heads E} (heads E)+DiskCovering.N29.Lower.Classification.OriginalAngles.corner d {x,y,tail E} (tail E)

theorem ledger (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (E : SmallFan D Q hb P x y)
    (xo : x∉positiveOwners d) (yo : y∉positiveOwners d) (xy : x≠y) : Ledger E := by
  let o:=ownerAt D hb;let A:=heads E;let B:=tail E;let f:=DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.row D hb x
  let F:=D.labels.1;let star:=F.filter (fun g=>x∈g);let S:=sideFaces F (positiveOwners d) x
  let L:Finset (Fin n):={x,y,A};let R:Finset (Fin n):={x,y,B}
  have own (j:Slot) : o j∈positiveOwners d := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ j)
  have ab : A≠B := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by native_decide : ∀ (i:Slot) (v:Fin 6),2≤v.val → i≠finish i v) _ _ (by rcases E.small with h|h <;> omega))
  have aX : A≠x := fun e=>xo (e ▸ own _);have aY : A≠y := fun e=>yo (e ▸ own _)
  have bX : B≠x := fun e=>xo (e ▸ own _);have bY : B≠y := fun e=>yo (e ▸ own _)
  have lr : L≠R := by intro eq;have br : A∈R := eq ▸ (by simp [L] : A∈L);simp [R,aX,aY,ab] at br
  have pair:=parent_faces E;have met:=parent_metric M cap E xo yo xy
  obtain ⟨full,angles⟩:=E.star A (own _) B (own _) ab pair.1 pair.2
  change star=insert L (insert R S) at full
  have rS : R∉S := fun h=>yo ((Finset.mem_filter.mp h).2.2 (Finset.mem_erase.mpr ⟨xy.symm,by simp [R]⟩))
  have lS : L∉S := fun h=>yo ((Finset.mem_filter.mp h).2.2 (Finset.mem_erase.mpr ⟨xy.symm,by simp [L]⟩))
  have lR : L∉insert R S := by simp [lr,lS]
  have size : star.card=E.width.val+2 := by rw [full,Finset.card_insert_of_notMem lR,Finset.card_insert_of_notMem rS,E.side_count]
  have spl := F.card_filter_add_card_filter_not (fun f=>x∈f)
  change star.card+(remains D x).card=F.card at spl
  have side:=sides E xo
  change (sites E).image f=S ∧ Function.Injective f at side
  refine ⟨pair,met,?_,?_,?_⟩
  · change (remains D x).card+E.width.val+2=F.card
    rw [size] at spl
    omega
  · intro T pos
    let measure:=area T d
    have area (a b c:Fin n) (h : ({a,b,c}:Finset (Fin n))∈D.labels.1) (sg : 0<orient (scaled d a) (scaled d b) (scaled d c)) :
        measure {a,b,c}=flux d a b+flux d b c+flux d c a := by
      rw [show measure {a,b,c}=|orient (scaled d a) (scaled d b) (scaled d c)|/2 from DiskCovering.N29.Lower.Classification.OriginalArea.area_three T pos h,abs_of_pos sg]
      dsimp [flux,orient,cross,vsub];ring
    have rev (a b:Fin n) : flux d a b= -flux d b a := by dsimp [flux,cross];ring
    have l : L={y,A,x} := by ext b;simp [L];tauto
    have rr : R={y,x,B} := by ext b;simp [R];tauto
    have ml:=area y A x (l ▸ pair.1) met.left
    have mr:=area y x B (rr ▸ pair.2) met.right
    rw [←l] at ml;rw [←rr] at mr
    have val (j:Slot) (mem:j∈sites E) : measure (f j)=rimFlux D hb j+(flux d (o (j+1)) x-flux d (o j) x) := by
      have row:=(Finset.mem_filter.mp (side.1 ▸ Finset.mem_image_of_mem f mem)).1
      have side' : (o j,o (j+1))∈D.labels.2 := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have neq (k) : o k≠x := fun e=>xo (e ▸ own k)
      have u:=B17.Classification.SeventeenEleven.Ear.Compound.rim_area T pos ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by decide : ∀ j:Slot,j≠j+1) j)) (neq j) (neq _) side' row
      change measure (f j)=(cross _ _+cross _ _+cross _ _)/2 at u
      have rev':=rev x (o j)
      dsimp [flux,rimFlux] at rev' ⊢;linarith only [u,rev']
    have summed:=Finset.sum_congr rfl val
    rw [Finset.sum_add_distrib,cancel E (fun j=>flux d (o j) x)] at summed
    have piece : (∑ g∈S,measure g)=∑ j∈sites E,measure (f j) := by rw [←side.1,Finset.sum_image side.2.injOn]
    have total:=(Finset.sum_filter_add_sum_filter_not F (fun g=>x∈g) measure)
    change (∑ g∈star,measure g)+(∑ g∈remains D x,measure g)=∑ g∈F,measure g at total
    rw [full,Finset.sum_insert lR,Finset.sum_insert rS,piece] at total
    have rim:=DiskCovering.N29.Lower.Classification.OriginalArea.stokes T d
    rw [(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2,Finset.sum_image (by intro a _ b _ eq;exact (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1 (congrArg Prod.fst eq))] at rim
    change (∑ g∈F,measure g)=∑ j,rimFlux D hb j at rim
    have separate:=Finset.sum_sdiff (f:=rimFlux D hb) (Finset.subset_univ (sites E))
    have pay : orient (scaled d y) (scaled d A) (scaled d B)/2=flux d y A+flux d A B+flux d B y := by dsimp [flux,orient,cross,vsub];ring
    change (∑ g∈remains D x,measure g)=_+flux d A B-orient (scaled d y) (scaled d A) (scaled d B)/2
    change (∑ j∈sites E,measure (f j))=(∑ j∈sites E,rimFlux D hb j)+(flux d B x-flux d A x) at summed
    linarith only [summed,total,rim,separate,pay,ml,mr,rev x B,rev x y]
  · change (∑ g∈S,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g x)=_ at angles
    rw [←side.1,Finset.sum_image side.2.injOn] at angles
    exact angles
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
