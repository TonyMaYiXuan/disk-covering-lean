module

public import DiskCovering.N29.Lower.B16.Leaf.SurgeryLedger
public import DiskCovering.N29.Lower.B16.Leaf.ClusterPrice
public import DiskCovering.N29.Lower.B15.ClusterPayment
meta import DiskCovering.N29.Lower.B16.Leaf.SurgeryLedger
meta import DiskCovering.N29.Lower.B16.Leaf.ClusterPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open B15.Classification.AnnularPrice.Cluster (outerFace row_one outer_injective aggregate_at charged Tariff)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

def ordinary (E : SmallFan D Q hb P x y) (j : Slot) := rimTriple D hb E.original.w j
def originalCore (_P : ShellPatch (positiveOwners d) Q D.labels.1) := onBlock D.labels.1 Q
def shellRows (P : ShellPatch (positiveOwners d) Q D.labels.1) := Finset.univ.image (outerFace P)
def outerRows (E : SmallFan D Q hb P x y) := (Finset.univ\sites E).image (ordinary E)

private theorem frame {k:ℕ} (hk : k=10 ∨ k=11) : B15.Classification.AnnularPrice.Cluster.Frame k := by rcases hk with rfl|rfl <;> unfold B15.Classification.AnnularPrice.Cluster.Frame Function.Injective <;> native_decide

theorem rim_owners (E : SmallFan D Q hb P x y) (j : Slot) :
    (ordinary E j∩positiveOwners d)=({j,j+1}:Finset Slot).image (ownerAt D hb) := by
  let o:=ownerAt D hb
  have own (k:Slot) : o k∈positiveOwners d := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ k)
  have no:=E.original.inner j
  ext u;simp only [ordinary,rimTriple,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,Finset.image_insert,Finset.image_singleton,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner]
  constructor
  · rintro ⟨rfl|rfl|rfl,h⟩
    · exact (no h).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨Or.inr (Or.inl rfl),own j⟩
    · exact ⟨Or.inr (Or.inr rfl),own (j+1)⟩

theorem rim_index (E : SmallFan D Q hb P x y) : Function.Injective (ordinary E) := by
  have uniq : Function.Injective (fun j:Slot=>({j,j+1}:Finset Slot)) := by decide
  intro a b h;apply uniq;apply Finset.image_injective (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1
  exact (rim_owners E a).symm.trans ((congrArg (fun f:Finset (Fin n)=>f∩positiveOwners d) h).trans (rim_owners E b))

theorem rim_count (E : SmallFan D Q hb P x y) (j : Slot) : ((ordinary E j)∩positiveOwners d).card=2 := by
  rw [rim_owners,Finset.card_image_of_injective _ (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1]
  simp [(by decide : ∀ s:Slot,s≠s+1) j]

def restHull (E : SmallFan D Q hb P x y) := originalCore P ∪ shellRows P ∪ outerRows E

theorem partition (A : Autonomous d m r D.labels Q) (sh : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Attached D Q x y) (E : SmallFan D Q hb P x y) :
    remains D x=restHull E ∧ Disjoint (originalCore P) (shellRows P) ∧ Disjoint (originalCore P∪shellRows P) (outerRows E) := by
  have out:=(Finset.mem_sdiff.mp (sh.1.symm ▸ Finset.mem_singleton_self x : x∈Residual.Bridge.Receiver.BridgeLeaf.rest (positiveOwners d) Q)).2
  have xn : x∉Q := fun h=>out (Finset.mem_union_left _ h)
  have xo : x∉positiveOwners d := fun h=>out (Finset.mem_union_right _ h)
  have own (s:Slot) : ownerAt D hb s∈positiveOwners d := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)
  have mem (i:Fin P.size) : P.vertices i∈Q := (Finset.mem_filter.mp (P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ i))).1
  have noShell (i:Fin P.size) : x∉outerFace P i := by
    rintro h;rcases Finset.mem_insert.mp h with eq|h
    · exact xn (eq.symm ▸ mem i)
    · rcases Finset.mem_insert.mp h with eq|h
      · exact xn (eq.symm ▸ mem _)
      · exact xo ((Finset.mem_singleton.mp h).symm ▸ P.genuine_owner i)
  have noRim (j:Slot) : x∈ordinary E j ↔ j∈sites E := by
    change (x∈({E.original.w j,ownerAt D hb j,ownerAt D hb (j+1)}:Finset (Fin n))) ↔ _
    have u (s:Slot) : x≠ownerAt D hb s := fun eq=>xo (eq.symm ▸ own s)
    simp only [Finset.mem_insert,Finset.mem_singleton,u,or_false]
    exact ⟨fun h => (E.apex j).mp h.symm,fun h => ((E.apex j).mpr h).symm⟩
  have core0 (f) (h:f∈originalCore P) : (f∩positiveOwners d).card=0 := by
    have z:Disjoint f (positiveOwners d) := Finset.disjoint_left.mpr (fun j hj=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp h).2 hj))
    rw [Finset.disjoint_iff_inter_eq_empty.mp z,Finset.card_empty]
  have shell1 (f) (h:f∈shellRows P) : (f∩positiveOwners d).card=1 := by
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_filter.mp (row_one P A j)).2
  have outer2 (f) (h:f∈outerRows E) : (f∩positiveOwners d).card=2 := by
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;exact rim_count E j
  refine ⟨?_,Finset.disjoint_left.mpr (fun f l r=>by have c:=core0 f l;have k:=shell1 f r;omega),?_⟩
  · ext f;constructor
    · intro h;obtain ⟨hf,away⟩:=Finset.mem_filter.mp h
      rcases (E.original.all_faces f).mp hf with c|⟨i,rfl⟩|⟨j,rfl⟩|l|r
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ c)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (outerFace P) (Finset.mem_univ i)))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (ordinary E) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,fun hit=>away ((noRim j).mpr hit)⟩))
      · exact (away (l.symm ▸ Finset.mem_insert_self _ _)).elim
      · exact (away (r.symm ▸ Finset.mem_insert_self _ _)).elim
    · intro h;rcases Finset.mem_union.mp h with inside|outside
      · rcases Finset.mem_union.mp inside with c|s
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp c).1,fun z=>xn ((Finset.mem_filter.mp c).2 z)⟩
        · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp s
          exact Finset.mem_filter.mpr ⟨P.outside i,noShell i⟩
      · obtain ⟨j,s,rfl⟩:=Finset.mem_image.mp outside
        exact Finset.mem_filter.mpr ⟨E.original.actual j,fun z=>(Finset.mem_sdiff.mp s).2 ((noRim j).mp z)⟩
  · apply Finset.disjoint_left.mpr
    intro f h z;have two:=outer2 f z;rcases Finset.mem_union.mp h with a|b
    · have zero:=core0 f a;omega
    · have one:=shell1 f b;omega

def tariff (three : Bool) : Tariff :=
  ⟨Cluster.rate three,Cluster.unit three,by cases three <;> norm_num [Cluster.rate],
    fun b _ lo hi => Cluster.price three b lo hi⟩

structure Clusters (E : SmallFan D Q hb P x y) : Prop where
  size : (originalCore P).card+P.size=22
  distinct : Function.Injective (outerFace P)
  division : remains D x=restHull E
  central_shell : Disjoint (originalCore P) (shellRows P)
  plain : Disjoint (originalCore P∪shellRows P) (outerRows E)
  charge : ∀ g:Bool,∀ T:Orientation D.labels,(∀ f,0<tripleArea d (T.val f)) →
    (∑ f∈originalCore P,area T d f)+(∑ j,charged (Cluster.rate g) T (outerFace P j))≤
      (22-(P.size:ℝ))*(13/10)+(P.size:ℝ)*(Cluster.unit g:ℝ)

theorem clusters (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (q : Q.card=12) (shell : P.size=10 ∨ P.size=11) (sh : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Attached D Q x y) (E : SmallFan D Q hb P x y) : Clusters E := by
  have c:=P.face_count;change (originalCore P).card+P.size+2=2*Q.card at c
  have size : (originalCore P).card+P.size=22 := by omega
  have eq:=partition A sh E
  refine ⟨size,outer_injective P A (frame shell),eq.1,eq.2.1,eq.2.2,?_⟩
  intro g T pos
  have price:=aggregate_at P (tariff g) A M cap T pos (frame shell)
  have n : ((originalCore P).card:ℝ)+P.size=22 := by exact_mod_cast size
  change (∑ f∈originalCore P,area T d f)+(∑ j,charged (Cluster.rate g) T (outerFace P j))≤
    ((originalCore P).card:ℝ)*(13/10)+(P.size:ℝ)*(Cluster.unit g:ℝ) at price
  linarith only [price,n]
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
