module

public import DiskCovering.N29.Lower.B17.Bridge.StarArea
public import DiskCovering.N29.Lower.B15.ClusterPayment
meta import DiskCovering.N29.Lower.B17.Bridge.StarArea
meta import DiskCovering.N29.Lower.B15.ClusterPayment

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Shell
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def unitPrice : ℚ := 8212/10000
theorem cluster_checks : ∀ b : Bool,run b DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta unitPrice ⟨0,11/7⟩ 12=true := by native_decide
def tariff : Tariff := {
  rate := DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta
  unit := unitPrice
  nonnegative := by norm_num [DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta]
  upper := by
    intro b x lo hi
    exact run_sound 12 (show Exact.Interval.Contains ⟨0,11/7⟩ x from
      ⟨by simpa using lo,by push_cast;linarith only [hi,Real.pi_lt_d6]⟩) lo hi (cluster_checks b)
}

private theorem frame10 (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10) : Frame P.size := by
  rw [hs];unfold Frame Function.Injective;native_decide

def Budget (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (z p : Fin n) : Prop :=
  row D 0=onBlock D.labels.1 Q ∧ (row D 0).card=10 ∧ (row D 1).card=12 ∧
  ∀ a∈positiveOwners d,∀ b∈positiveOwners d,a≠b →
    ({z,p,a}:Finset (Fin n))∈D.labels.1 → ({z,p,b}:Finset (Fin n))∈D.labels.1 →
    ∀ ori : Orientation D.labels,(∀ f,0<tripleArea d (ori.val f)) →
    let caps : Finset (Finset (Fin n)) := {{z,p,a},{z,p,b}}
    (∑ f∈row D 0,area ori d f)+(∑ f∈row D 1\caps,charged DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta ori f)≤5303/250

theorem original (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10) (q : Q.card=11)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (hn : n=29) (short : K10.Classification.SeventeenTen.BridgeEars.short D hb) {z p : Fin n}
    (alone : rest (positiveOwners d) Q={z}) (parent : Q.filter (fun i => i∈neighbors D.labels.1 z)={p}) :
    Budget D Q z p := by
  let O := positiveOwners d
  let C := onBlock D.labels.1 Q
  let F := D.labels.1
  have zr : z∈rest O Q := alone.symm ▸ Finset.mem_singleton_self z
  have zpQ : z∉Q := fun h => (Finset.mem_sdiff.mp zr).2 (Finset.mem_union_left _ h)
  have zo : z∉O := fun h => (Finset.mem_sdiff.mp zr).2 (Finset.mem_union_right _ h)
  have pq := (Finset.mem_filter.mp (parent.symm ▸ Finset.mem_singleton_self p)).1
  have po := Finset.disjoint_left.mp A.nonowners pq
  have zero : row D 0=C := by
    ext f
    simp only [row,C,onBlock,Finset.mem_filter,Finset.card_eq_zero,←Finset.disjoint_iff_inter_eq_empty]
    constructor
    · rintro ⟨hf,dis⟩
      refine ⟨hf,?_⟩
      intro j hj
      rcases site_cases z alone j with jq|jo|eq
      · exact jq
      · exact (Finset.disjoint_left.mp dis hj jo).elim
      · have hz : z∈f := by simpa only [eq] using hj
        have sub : f.erase z⊆{p} := by
          intro u mu
          obtain ⟨uz,uf⟩ := Finset.mem_erase.mp mu
          have uq := (site_cases z alone u).resolve_right (fun t => t.elim (Finset.disjoint_left.mp dis uf) uz)
          exact parent ▸ Finset.mem_filter.mpr ⟨uq,adjacent_of_face hf uz.symm hz uf⟩
        have size := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem hz,(D.incidences.faces _ hf).1,Finset.card_singleton] at size
        omega
    · rintro ⟨hf,sub⟩
      exact ⟨hf,Finset.disjoint_left.mpr (fun j h => Finset.disjoint_left.mp A.nonowners (sub h))⟩
  have core := P.face_count
  change C.card+P.size+2=2*Q.card at core
  have ct : C.card=10 := by omega
  have o17 := outer_count D hb P A short
  have orig := D.incidences.face_count
  change F.card+(positiveOwners d).card+2=2*n at orig
  let low := F.filter (fun f => ¬1<(f∩O).card)
  have rt := F.card_filter_add_card_filter_not (fun f => 1<(f∩O).card)
  change (outerRows D).card+low.card=F.card at rt
  have partition : low=row D 0∪row D 1 := by
    ext f;change (f∈F.filter _) ↔ (f∈F.filter _∪F.filter _)
    simp only [Finset.mem_filter,Finset.mem_union]
    by_cases hf : f∈F
    · simp only [hf,true_and]
      change (¬1<(f∩O).card) ↔ ((f∩O).card=0 ∨ (f∩O).card=1)
      omega
    · simp only [hf,false_and,or_self]
  have dis : Disjoint (row D 0) (row D 1) := Finset.disjoint_left.mpr (fun f h m =>
    (by have a := (Finset.mem_filter.mp h).2;have b := (Finset.mem_filter.mp m).2;omega))
  rw [partition,Finset.card_union_of_disjoint dis,zero] at rt
  have count : (row D 1).card=12 := by omega
  refine ⟨zero,zero.symm ▸ ct,count,?_⟩
  intro a ao b bo ab lf rf ori pos
  let L : Finset (Fin n) := {z,p,a}
  let R : Finset (Fin n) := {z,p,b}
  let caps : Finset (Finset (Fin n)) := {L,R}
  let extFaces := Finset.univ.image (outerFace P)
  have sep : a≠z ∧ a≠p := ⟨fun e => zo (e ▸ ao),fun e => po (e ▸ ao)⟩
  have lr : L≠R := by intro e;have m : a∈R := e ▸ (by simp [L] : a∈L);simp [R,sep.1,sep.2,ab] at m
  have owner1 (k : Fin n) (ko : k∈O) (h : ({z,p,k}:Finset (Fin n))∈F) : {z,p,k}∈row D 1 := by
    refine Finset.mem_filter.mpr ⟨h,?_⟩
    have use : ({z,p,k}:Finset (Fin n))∩O={k} := by
      ext j;simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨rfl|rfl|eq,jm⟩
        · exact (zo jm).elim
        · exact (po jm).elim
        · exact eq
      · rintro rfl;exact ⟨Or.inr (Or.inr rfl),ko⟩
    rw [use,Finset.card_singleton]
  have sc : caps⊆row D 1 := by simpa [caps,Finset.insert_subset_iff] using And.intro (owner1 a ao lf) (owner1 b bo rf)
  have rem := Finset.card_sdiff_add_card_eq_card sc
  have nc : caps.card=2 := by simp [caps,lr]
  have ten : (row D 1\caps).card=10 := by omega
  have cyc := frame10 P hs
  have inc (i : Fin P.size) : P.vertices i∈Q :=
    (Finset.mem_filter.mp (P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ i))).1
  have avoid (i : Fin P.size) : z∉outerFace P i := by
    change z∉({P.vertices i,P.vertices (finRotate P.size i),P.supporter i}:Finset (Fin n))
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e|e)
    · exact zpQ (e.symm ▸ inc _)
    · exact zpQ (e.symm ▸ inc _)
    · exact zo (e.symm ▸ P.genuine_owner i)
  have ex : extFaces=row D 1\caps := by
    apply Finset.eq_of_subset_of_card_le
    · intro f h;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_sdiff.mpr ⟨row_one P A i,?_⟩
      rintro m;simp only [caps,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with e|e <;> exact avoid i (e.symm ▸ Finset.mem_insert_self _ _)
    · change (row D 1\caps).card≤(Finset.univ.image (outerFace P)).card
      rw [ten,Finset.card_image_of_injective _ (outer_injective P A cyc),Finset.card_univ,Fintype.card_fin,hs]
  have total := aggregate_at P tariff A M cap ori pos cyc
  change (∑ f∈row D 0,area ori d f)+(∑ f∈row D 1\caps,charged DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta ori f)≤_
  rw [zero,←ex,Finset.sum_image (outer_injective P A cyc).injOn]
  change (∑ f∈C,area ori d f)+(∑ i,charged DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta ori (outerFace P i))≤(C.card:ℝ)*(13/10)+(P.size:ℝ)*unitPrice at total
  have hsize : (P.size:ℝ)=10 := by exact_mod_cast hs
  rw [hsize,ct] at total
  norm_num [unitPrice] at total ⊢
  exact total

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Shell
