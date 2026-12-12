module

public import DiskCovering.N29.Lower.B17.K10.ShellClusterSign
public import DiskCovering.N29.Lower.B17.K10.Twin.Budget
meta import DiskCovering.N29.Lower.B17.K10.ShellClusterSign

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Bridge.Classification.SeventeenBridgeCorner
open scoped BigOperators Classical
abbrev Cell := Fin 471
abbrev V := Fin 12
abbrev S := Fin 10
def corner (k : Cell) (f : V) : Trio V:=(Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner k f 0,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner k f 1,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner k f 2)
def touching (k : Cell) (i j : V) := decide (i≠j ∧ ∃ e∈edges (corner k i),e.swap∈edges (corner k j))
def neighbors (k : Cell) (i : V) := Finset.univ.filter (fun j=>touching k i j)
def expand (r : V→Finset V) : Nat→Finset V
  | 0=>{0}
  | n+1=>let old:=expand r n;old∪old.biUnion r
def connected (k : Cell) := let tab:=Array.ofFn (neighbors k);expand (fun i=>tab.getD i.val ∅) 11=Finset.univ
instance (k : Cell) : Decidable (connected k):=by unfold connected;infer_instance
theorem census : (∀ k:Cell,connected k) ∧ ∀ (k:Cell) (j:S),∃ f : V,(Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1))∈edges (corner k f):=by native_decide

theorem universal_sign (k : Cell) (s : V→Bool) (adj : ∀ i j,touching k i j=true→s i=s j) : ∀ i,s i=s 0:=by
  have covered:=census.1 k
  change expand (fun i : V=>(Array.ofFn (neighbors k)).getD i.val ∅) 11=Finset.univ at covered
  have tab : (fun i : V=>(Array.ofFn (neighbors k)).getD i.val ∅)=neighbors k:=by funext i;simp [Array.getD,i.isLt]
  rw [tab] at covered
  have visit (n : Nat): ∀ j∈expand (neighbors k) n,s j=s 0:=by
    induction n with
    | zero=>intro j h;rw [Finset.mem_singleton.mp h]
    | succ n ih=>
      intro j h;rcases Finset.mem_union.mp h with atOld|next
      · exact ih j atOld
      · obtain ⟨i,hi,h⟩:=Finset.mem_biUnion.mp next
        exact (adj i j (Finset.mem_filter.mp h).2).symm.trans (ih i hi)
  intro i;exact visit 11 i (covered.symm ▸ Finset.mem_univ i)

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
def sites (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) := Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose
def central (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (f : V) := lift3 (sites C) (corner C.key f)
def side (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (j : S) : Trio (Fin n):=
  (sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1)),sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j),Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j)

theorem central_set (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (f : V) :
    verts (central C f)=Central.Classification.SeventeenCentral.Network.central C.labels C.key C.pose f:=by
  have eq:=congrArg (fun F : Finset V=>F.map (sites C)) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.table.2.1 C.key f)
  simpa only [central,verts,lift3,corner,Finset.map_insert,Finset.map_singleton,Central.Classification.SeventeenCentral.Network.central,sites] using eq

theorem central_real (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (f : V) : verts (central C f)∈onBlock D.labels.1 Q:=by
  rw [central_set,←Central.Classification.SeventeenCentral.Network.central_image C.labels C.key C.pose C.agrees]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ f)

theorem side_real (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (j : S) : verts (side C j)∈D.labels.1:=by
  have h:=seam_at_pose C C.pose j
  have shellId (a : S) : indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.sh a)=sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex a):=center_at_pose C C.pose _
  simpa only [verts,side,shellId,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner,owner_at_pose,Finset.insert_comm] using h

theorem distinct (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (A : Autonomous d mark r D.labels Q) :
    Function.Injective (fun f=>verts (central C f)) ∧ Function.Injective (fun j=>verts (side C j)) ∧
    (∀ f j,verts (central C f)≠verts (side C j)) ∧ ∀ j,verts (side C j)∈row D 1:=by
  have no (i : V) : sites C i∉positiveOwners d:=by
    have mem : C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose i) ∈ Finset.univ.image C.labels.core :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [C.labels.core_set] at mem
    exact Finset.disjoint_left.mp A.nonowners mem
  have own (j : S): Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j∈positiveOwners d:=by
    rw [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner,owner_at_pose];exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sub (f) : verts (central C f)⊆Q:=(Finset.mem_filter.mp (central_real C f)).2
  have inter (j) : verts (side C j)∩positiveOwners d={Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j}:=by
    ext i;simp only [verts,side,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,h⟩
      · exact (no _ h).elim
      · exact (no _ h).elim
      · rfl
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),own _⟩
  have pair (j:S) : (verts (side C j)).filter (·∉positiveOwners d)=
      ({j,j+1}:Finset S).image (fun a=>sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex a)):=by
    simp only [verts, side, Finset.filter_insert, Finset.filter_singleton, no,
      not_not.mpr (own j), not_false_eq_true, ite_true, ite_false, Finset.insert_empty,
      Finset.image_insert, Finset.image_singleton, Finset.insert_comm]
  refine ⟨fun _ _ eq=>Central.Classification.SeventeenCentral.Network.central_injective C.labels C.key C.pose (by simpa only [←central_set] using eq),?_,?_,?_⟩
  · intro i j h
    have eq:=congrArg (fun F : Finset (Fin n)=>F.filter (·∉positiveOwners d)) h;rw [pair,pair] at eq
    have inj:Function.Injective (fun a=>sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex a)):=(sites C).injective.comp (by decide : Function.Injective Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex)
    exact (by decide : Function.Injective (fun j:S=>({j,j+1}:Finset S))) (Finset.image_injective inj eq)
  · intro f j same
    have yes : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j∈verts (side C j):=by simp [verts,side]
    exact Finset.disjoint_left.mp A.nonowners (sub f (same.symm ▸ yes)) (own _)
  · intro j;exact Finset.mem_filter.mpr ⟨side_real C j,by rw [inter];simp⟩

structure SameOrientation (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (T : Orientation D.labels) (b : Bool) : Prop where
  core : ∀ f,directed b (value (DiskCovering.N29.Lower.Classification.OriginalArea.p d) (central C f))=area T d (verts (central C f))
  signs : ∀ f,Sign T (central C f) (Finset.mem_filter.mp (central_real C f)).1 b
  outside : ∀ j,directed b (value (DiskCovering.N29.Lower.Classification.OriginalArea.p d) (side C j))=area T d (verts (side C j))

theorem orient_all (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (A : Autonomous d mark r D.labels Q) (T : Orientation D.labels) :
    ∃ b : Bool,SameOrientation C T b:=by
  obtain ⟨cinj,_,dis,_⟩:=distinct C A
  choose color sig using fun f=>sign_exists T (central C f) (Finset.mem_filter.mp (central_real C f)).1
  have shared : ∀ i,color i=color 0:=by
    apply universal_sign C.key
    intro i j ij
    obtain ⟨ne,⟨u,v⟩,left,right⟩:=of_decide_eq_true ij
    exact connected_sign T (sig i) (sig j) (cinj.ne ne) (lift_edges (sites C) _ left) (lift_edges (sites C) _ right)
  refine ⟨color 0,fun f=>shared f ▸ (sig f).oriented d,fun f=>shared f ▸ sig f,?_⟩
  intro j
  obtain ⟨other,sgn⟩:=sign_exists T (side C j) (side_real C j)
  obtain ⟨f,has⟩:=census.2 C.key j
  have out : (sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1)),sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j))∈edges (side C j):=by simp [edges,side]
  have eq:=connected_sign T (sig f) sgn (dis f j) (lift_edges (sites C) _ has) out
  rw [←shared f,eq];exact sgn.oriented d

theorem sum_rows (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (pay : Finset (Fin n)→ℝ) :
    (∑ f,pay (verts (central C f)))+(∑ j,pay (verts (side C j)))=∑ f∈innerRows D,pay f:=by
  obtain ⟨ci,si,sep,sideRow⟩:=distinct C A
  let F:=(Finset.univ : Finset V).image (fun f=>verts (central C f))
  let G:=(Finset.univ : Finset S).image (fun j=>verts (side C j))
  have included : F∪G⊆innerRows D:=by
    intro f h
    rcases Finset.mem_union.mp h with a|b
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp a
      have real:=Finset.mem_filter.mp (central_real C j)
      have dj : Disjoint (verts (central C j)) (positiveOwners d):=Finset.disjoint_left.mpr fun z hz=>Finset.disjoint_left.mp A.nonowners (real.2 hz)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨real.1,by rw [Finset.disjoint_iff_inter_eq_empty.mp dj];rfl⟩)
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp b;exact Finset.mem_union_right _ (sideRow j)
  have dis : Disjoint F G:=by
    apply Finset.disjoint_left.mpr
    rintro f h g;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp g;exact sep i j eq.symm
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have size:=(inside_count A C.patch hb hn short)
  have all : F∪G=innerRows D:=Finset.eq_of_subset_of_card_le included (by
    rw [size,Finset.card_union_of_disjoint dis];simp [F,G,Finset.card_image_of_injective _ ci,Finset.card_image_of_injective _ si])
  rw [←all,Finset.sum_union dis,Finset.sum_image ci.injOn,Finset.sum_image si.injOn]
theorem cover_all (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) :
    (∑ f,area T d (verts (central C f)))+(∑ j,area T d (verts (side C j)))=∑ f∈innerRows D,area T d f:=
  sum_rows C M A hn coarse cap (area T d)
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
