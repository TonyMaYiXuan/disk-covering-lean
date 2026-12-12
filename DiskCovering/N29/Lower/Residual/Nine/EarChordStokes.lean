module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordMin
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedMeasured

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (Exterior)
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17)
open DiskCovering.N29.Lower.Residual.Receiver (kept keys)
open Geometry.Basic (cross length vsmul vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.K11.Classification.SeventeenEleven.Ear B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain Classification.OriginalArea
open Exact.Interval
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}

def earGroup (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=17) :=
  (origins D hb).image (triangle D hb)
def smallGroup (E : B17.K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) := (B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)).image (B17.K11.Classification.SeventeenEleven.Ear.Many.face E)
def clippedFlux (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=17) (i : Slot) :=
  cross (B17.K11.Classification.SeventeenEleven.scaled d (ownerAt D hb i)) (B17.K11.Classification.SeventeenEleven.scaled d (ownerAt D hb (B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))/2

private theorem earsum (X : Exterior D Q hb P) (f : Slot→ℝ) :
    let S:=origins D hb
    let C:=B17.K11.Classification.SeventeenEleven.Ear.Many.kept S\S
    (∑ i∈C,f i)+(∑ i∈S,(f i+f (i+1)))=∑ i,f i := by
  let S:=origins D hb
  have sep : Disjoint S (S.image tip) := by apply Finset.disjoint_left.mpr;rintro i hi hj;obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj;exact (X.separated k hk).1 hi
  have all:=Finset.sum_sdiff (Finset.subset_univ (S∪S.image tip)) (f:=f)
  rw [Finset.sum_union sep,Finset.sum_image B17.K11.Classification.SeventeenEleven.Ear.Many.keys.1.injOn] at all
  have eq : (B17.K11.Classification.SeventeenEleven.Ear.Many.kept S\S)=Finset.univ\(S∪S.image tip) := by ext x;simp [B17.K11.Classification.SeventeenEleven.Ear.Many.kept];tauto
  dsimp only;rw [eq];simpa only [Finset.sum_add_distrib,tip,nextOwner] using all

theorem turns (X : Exterior D Q hb P) (M : CappedMinimum 29 n r d) :
    2*Real.pi≤∑ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i := by
  let S:=origins D hb;let C:=B17.K11.Classification.SeventeenEleven.Ear.Many.kept S\S
  have sum:=Finset.sum_sdiff (f:=B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb) (B17.K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb)
  rw [←sum]
  have a : (∑ i∈C,B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i)=∑ i∈C,ownerTurn D hb i := by
    apply Finset.sum_congr rfl
    intro i h
    have out : i∉origins D hb := (Finset.mem_sdiff.mp h).2
    simp [B17.K11.Classification.SeventeenEleven.Ear.Many.advance,out]
  have b : (∑ i∈S,B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i)=∑ i∈S,(ownerTurn D hb i+ownerTurn D hb (i+1)) := Finset.sum_congr rfl (fun i h => by simp [B17.K11.Classification.SeventeenEleven.Ear.Many.advance,show i∈origins D hb from h,tip,nextOwner])
  rw [a,b,earsum X];exact border_turn D hb M

theorem clipped_stokes (X : Exterior D Q hb P) (T : Orientation D.labels) :
    (∑ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),clippedFlux D hb i)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*
      ((∑ f∈D.labels.1,raw T d f)-(∑ f∈earGroup D hb,raw T d f)) := by
  let S:=origins D hb;let C:=B17.K11.Classification.SeventeenEleven.Ear.Many.kept S\S;let o:=ownerAt D hb
  let Z:=fun i : Slot=>B17.K11.Classification.SeventeenEleven.scaled d (o i);let u:=fun i : Slot=> cross (Z i) (Z (i+1))/2
  let V:=clippedFlux D hb;let w:=fun i : Slot=>(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (triangle D hb i)
  have ordinary (i : Slot) (h : i∈C) : V i=u i := by
    have out : i∉origins D hb := (Finset.mem_sdiff.mp h).2
    simp only [V,clippedFlux,B17.K11.Classification.SeventeenEleven.Ear.Many.next,ite_eq_right out,tip,nextOwner,u,Z,o]
  have cut (i : Slot) (h : i∈S) : V i+w i=u i+u (i+1) := by
    have tri : triangle D hb i=({o i,o (i+1),o (i+2)}:Finset (Fin n)) := by simp [triangle,start,tip,nextOwner,o,show i+1+1=i+2 by abel]
    have distinct := (by decide : ∀ i : Slot,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
    have face : ({o i,o (i+1),o (i+2)}:Finset (Fin n))∈D.labels.1 := tri ▸ (Finset.mem_filter.mp h).2
    have border : (o i,o (i+1))∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have raw:=rim_raw T ((rim17 D hb).1.ne distinct.1) ((rim17 D hb).1.ne distinct.2.1) ((rim17 D hb).1.ne distinct.2.2) border face
    have hit : i∈origins D hb := h
    simp only [V,clippedFlux,B17.K11.Classification.SeventeenEleven.Ear.Many.next,ite_eq_left hit,w,tri,u,tip,nextOwner,show i+1+1=i+2 by abel]
    dsimp only [o,Z]
    rw [raw]
    dsimp [B17.K11.Classification.SeventeenEleven.scaled,vsmul,cross,vsub,orient]
    ring
  have ea:=Finset.sum_congr rfl cut
  rw [Finset.sum_add_distrib] at ea
  have parts:=earsum X u
  change (∑ i∈C,u i)+(∑ i∈S,(u i+u (i+1)))=∑ i,u i at parts
  rw [←Finset.sum_congr rfl ordinary,←ea] at parts
  have split:=Finset.sum_sdiff (f:=V) (B17.K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb)
  change (∑ i∈C,V i)+(∑ i∈S,V i)=_ at split
  have orig : (B18.Classification.Eighteen.Chord.q:ℝ)^2*(∑ f∈D.labels.1,raw T d f)=∑ i,u i := by
    rw [raw_stokes,(rim17 D hb).2.2,Finset.sum_image]
    · rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;dsimp [u,Z,o,B17.K11.Classification.SeventeenEleven.scaled,vsmul,cross,nextOwner];ring
    · intro i _ j _ eq;exact (rim17 D hb).1 (congrArg Prod.fst eq)
  have inj:= (Finset.image_injective (rim17 D hb).1).comp B17.K11.Classification.SeventeenEleven.Ear.Many.starts_injective
  have sparse : (B18.Classification.Eighteen.Chord.q:ℝ)^2*(∑ f∈earGroup D hb,raw T d f)=∑ i∈S,w i := by
    rw [Finset.mul_sum]
    change (∑ f∈S.image (Finset.image (ownerAt D hb)∘start),(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d f)=_
    exact Finset.sum_image inj.injOn
  rw [mul_sub,orig,sparse];linarith only [split,parts]

/-- The same original annulus supplies the three coordinates of every SOO
and the injective indexing of the area deducted for a charged kept OO side. -/
theorem distinct_soo (E : B17.K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) : Set.InjOn (B17.K11.Classification.SeventeenEleven.Ear.Many.face E) (B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) := by
  let S:=origins D hb;let o:=ownerAt D hb;let O:=positiveOwners d
  have own (i : Slot) : o i∈O := by
    change ownerAt D hb i∈positiveOwners d
    rw [←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have part (i : Slot) (h : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S) : (B17.K11.Classification.SeventeenEleven.Ear.Many.face E i).filter (·∈O)=(B17.K11.Classification.SeventeenEleven.Ear.Many.ends S i).image o := by
    let j := B17.K11.Classification.SeventeenEleven.Ear.Many.next S i
    have non : E.w i∉O := E.non i h
    simp only [B17.K11.Classification.SeventeenEleven.Ear.Many.face,B17.K11.Classification.SeventeenEleven.Ear.Many.ends,Finset.image_insert,Finset.image_singleton]
    change ({E.w i,o i,o j}:Finset (Fin n)).filter (·∈O)={o i,o j}
    simp only [Finset.filter_insert,Finset.filter_singleton,ite_eq_right non,ite_eq_left (own i),
      ite_eq_left (own j)]
  intro i h j k eq
  have same:=congrArg (Finset.filter (fun a => a∈O)) eq
  rw [part i h,part j k] at same
  exact B17.K11.Classification.SeventeenEleven.Ear.Many.ends_injective S (Finset.image_injective (rim17 D hb).1 same)

theorem net_stokes (X : Exterior D Q hb P) (T : Orientation D.labels) :
    (∑ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),(clippedFlux D hb i-(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (B17.K11.Classification.SeventeenEleven.Ear.Many.face X.actual i)))=
      (B18.Classification.Eighteen.Chord.q:ℝ)^2*((∑ f∈D.labels.1,raw T d f)-(∑ f∈earGroup D hb,raw T d f)-(∑ f∈smallGroup X.actual,raw T d f)) := by
  rw [Finset.sum_sub_distrib,clipped_stokes X T,←Finset.mul_sum,smallGroup,Finset.sum_image (distinct_soo X.actual)]
  ring

/-- The physical disk selects a single modulus bin at every vertex. Both uses
of a vertex in the original retained cycle consequently have the same bin. -/
theorem original_prices (X : Exterior D Q hb P) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (two : Bool) : ∃ binAt : Slot→Radial,
    (∀ i,Contains (bin (binAt i)) (length (B17.K11.Classification.SeventeenEleven.scaled d (ownerAt D hb i)))) ∧
    (∀ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),let b:=decide (i∈origins D hb);let j:=B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
      (price two:ℝ)*B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc (weight two b (binAt i) (binAt j)):ℝ)≤
        clippedFlux D hb i-(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (B17.K11.Classification.SeventeenEleven.Ear.Many.face X.actual i)) := by
  choose binAt fits using fun i => radial_cover (B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap i)
  refine ⟨binAt,fits,?_⟩;intro i hi
  obtain ⟨_,_,j,_,_,range⟩:=subdivision X.actual M coarse cap i hi
  exact weight_paid X.actual M coarse cap T two i hi _ _ j (fits i) (fits _) range

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
