module

public import DiskCovering.N28.Lower.Classification.GraphMatches
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
meta import DiskCovering.N28.Lower.Classification.GraphMatches

@[expose] public section

/-! For the three-deep disk, the two rings of actual incident faces already
account for 62 different edges. At least six neighbors at each deep vertex
force the three remaining edges to join the three deep vertices. -/
namespace DiskCovering.N28.Lower.B16.CandidateEdges
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (unitDisk_iff)
open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.CandidateGraph

def outer (i : Fin 16) : Fin 28 := i.castLE (by decide)
def shell (i : Fin 9) : Fin 28 := ⟨16+i.val,by omega⟩
def deep (i : Fin 3) : Fin 28 := ⟨25+i.val,by omega⟩
def succ16 (i : Fin 16) := Fin.ofNat 16 (i.val+1)
def succ9 (i : Fin 9) := Fin.ofNat 9 (i.val+1)

/-- Shell vertex opposite each outer edge, then deep vertex opposite each shell edge. -/
def outerWord : Fin 16 → Fin 9 := (#v[0,1,2,2,3,3,4,4,5,5,6,6,7,8,8,0].get)
def innerWord : Fin 9 → Fin 3 := ![2,0,0,0,1,1,1,2,2]
def outFace (i : Fin 16) : Finset (Fin 28) := {outer i,outer (succ16 i),shell (outerWord i)}
def inFace (i : Fin 9) : Finset (Fin 28) := {shell i,shell (succ9 i),deep (innerWord i)}
def annularFaces := Finset.univ.image outFace ∪ Finset.univ.image inFace

def known : Finset (Finset (Fin 28)) := annularFaces.biUnion (fun f => f.powersetCard 2)
def incident (E : Finset (Finset (Fin 28))) (z : Fin 28) := E.filter (fun e => z∈e)

private theorem counts : known.card=62 ∧ ∀ i, (incident known (deep i)).card=4 := by native_decide

/-- The source-table labels in outer, then shell, then deep order. -/
def rank : Fin 28 → Fin 28 := (#v[7,8,9,10,11,12,13,14,15,0,1,2,27,25,26,23,17,20,24,16,18,19,21,22,4,3,6,5].get)
def unrank : Fin 28 → Fin 28 := (#v[9,10,11,25,24,27,26,0,1,2,3,4,5,6,7,8,19,16,20,21,17,22,23,15,18,13,14,12].get)
def index : Equiv.Perm (Fin 28) := ⟨rank,unrank,by decide +kernel,by decide +kernel⟩

def DD (a b : Fin 28) : Prop := ∃ i j : Fin 3, a=deep i ∧ b=deep j ∧ i≠j
instance (a b : Fin 28) : Decidable (DD a b) := by unfold DD; infer_instance

theorem requirements : ∀ k : Fin 27, let p := activeTriple k
    let fits (a b : Fin 28) := {rank a,rank b}∈known ∨ DD (rank a) (rank b)
    fits p.1 p.2.1 ∧ fits p.2.1 p.2.2 ∧ fits p.2.2 p.1 := by native_decide

theorem rim : ∀ (i : Fin 16) (v : Fin 28),
    v∈Upper.members (Root.contact (i.castLE (by decide))) → rank v=outer i ∨ rank v=outer (succ16 i) := by decide +kernel

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {C : BoundaryCycle d}

def pull (L : Equiv.Perm (Fin 28)) (d : Fin 28 → Point) : Finset (Finset (Fin 28)) :=
  (voronoiEdges d).image (fun f => f.map L.symm.toEmbedding)

theorem pull_mem (L : Equiv.Perm (Fin 28)) (f : Finset (Fin 28)) :
    f ∈ pull L d ↔ f.map L.toEmbedding ∈ voronoiEdges d := by
  constructor
  · rintro hm
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hm
    have he : (g.map L.symm.toEmbedding).map L.toEmbedding=g := by ext k; simp [Finset.mem_map_equiv]
    rwa [he]
  · intro hf
    apply Finset.mem_image.mpr
    exact ⟨_,hf,by ext k; simp [Finset.mem_map_equiv]⟩

theorem pull_pair (L : Equiv.Perm (Fin 28)) (a b : Fin 28) :
    {a,b} ∈ pull L d ↔ VoronoiAdjacent d (L a) (L b) := by
  rw [pull_mem]
  simpa only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
    voronoiDualGraph] using pair_mem_voronoiEdges_iff d (L a) (L b)

private theorem total (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (L : Equiv.Perm (Fin 28)) :
    (pull L d).card=65 := by
  have he := voronoi_dual_euler d (fun i => (unitDisk_iff _).mpr (by nlinarith only [hn.radial_wall i,sq_nonneg upperRadius])) hn.no_four_cocircular
  have hf := Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ])
  rw [pull,Finset.card_image_of_injective _ (Finset.map_injective _)]
  omega

private theorem pull_card (L : Equiv.Perm (Fin 28)) {e : Finset (Fin 28)} (he : e∈pull L d) : e.card=2 := by
  have h := (mem_voronoiEdges_iff d _).mp ((pull_mem _ _).mp he)
  simpa using h.1

private theorem pair_of_two {a b : Fin 28} {e : Finset (Fin 28)} (ha : a∈e) (hb : b∈e)
    (hab : a≠b) (he : e.card=2) : e={a,b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hk : k=a ∨ k=b) with rfl|rfl
    · exact ha
    · exact hb
  · simp [hab,he]

private theorem count_neighbors (L : Equiv.Perm (Fin 28)) (z : Fin 28) :
    (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (L z)).card ≤ (incident (pull L d) z).card := by
  let pair (v : Fin 28) : Finset (Fin 28) := {z,L.symm v}
  have hinj : Set.InjOn pair (↑(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (L z))) := by
    intro a ha b hb h
    have hzs : z≠L.symm a := fun he => (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp ha).1 (by simpa using congrArg L he)
    have hm : L.symm a ∈ pair b := h ▸ (by simp [pair] : L.symm a ∈ pair a)
    exact L.symm.injective (by simpa [pair,hzs.symm] using hm)
  have hsub : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (L z)).image pair ⊆ incident (pull L d) z := by
    rintro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    apply Finset.mem_filter.mpr
    refine ⟨(pull_pair L z _).mpr ?_,by simp [pair]⟩
    simpa using Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hv
  simpa only [Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub

/-- A degree-six condition on just the three specified sites suffices.
For each two of them at least two of the same three unused edges touch
one, and at least two touch the other. An edge touches them both. -/
theorem deep_complete (L : Equiv.Perm (Fin 28)) (hn : NormalizedCover d upperRadius) (h16 : C.count=16)
    (hknown : known ⊆ pull L d)
    (hdeg : ∀ i, 6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (L (deep i))).card)
    {a b : Fin 3} (hab : a≠b) : VoronoiAdjacent d (L (deep a)) (L (deep b)) := by
  let R := pull L d \ known
  have hc : R.card=3 := by
    have H := Finset.card_sdiff_add_card_eq_card hknown
    have h := total hn h16 L
    change (pull L d \ known).card=3
    have h62 := counts.1
    omega
  have hr (i : Fin 3) : 2≤(incident R (deep i)).card := by
    let z := deep i
    have hsub : incident known z ⊆ incident (pull L d) z := Finset.filter_subset_filter _ hknown
    have H := Finset.card_sdiff_add_card_eq_card hsub
    have he : incident (pull L d) z \ incident known z = incident R z := by
      ext t
      simp only [incident, Finset.mem_sdiff, Finset.mem_filter, R]
      constructor
      · rintro ⟨⟨ht, hz⟩, hnot⟩
        exact ⟨⟨ht, fun hk => hnot ⟨hk, hz⟩⟩, hz⟩
      · rintro ⟨⟨ht, hnot⟩, hz⟩
        exact ⟨⟨ht, hz⟩, fun h => hnot h.1⟩
    rw [he] at H
    have h6 := (hdeg i).trans (count_neighbors L (deep i))
    have h4 : (incident known (deep i)).card = 4 := counts.2 i
    change 2≤(incident R z).card
    change (incident known z).card=4 at h4
    change 6≤(incident (pull L d) z).card at h6
    omega
  have hsum := Finset.card_union_add_card_inter (incident R (deep a)) (incident R (deep b))
  have hu : (incident R (deep a) ∪ incident R (deep b)).card ≤ R.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))
  have hn0 : 0<(incident R (deep a) ∩ incident R (deep b)).card := by
    have h1 := hr a
    have h2 := hr b
    omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hn0
  obtain ⟨⟨heR,hea⟩,⟨_,heb⟩⟩ := (Finset.mem_inter.mp he).imp Finset.mem_filter.mp Finset.mem_filter.mp
  have hE : e∈pull L d := (Finset.mem_sdiff.mp heR).1
  have hne : deep a ≠ deep b := by intro HH; apply hab; apply Fin.ext; have H := congrArg Fin.val HH; dsimp [deep] at H; omega
  have eq := pair_of_two hea heb hne (pull_card L hE)
  exact (pull_pair L _ _).mp (eq ▸ hE)

structure RingFrame {d : Fin 28 → Point} (C : BoundaryCycle d) where
  sixteen : C.count=16
  labels : Equiv.Perm (Fin 28)
  frame : Geometry.Rod.BoundaryPhase.CyclicMap 16
  ends : ∀ i : Fin 16, let k : Fin C.count := ⟨frame.index i.val,sixteen.symm ▸ frame.index_lt i.val⟩
    ({labels (outer i),labels (outer (succ16 i))}:Finset (Fin 28))={C.owner k,C.owner (C.next k)}

/-- Two circles of locally incident triples imply every active original contact.
No deep-deep edge, triangle at a port, or 38-face matching is an input. -/
def contacts_of_rings (F : RingFrame C) (hn : NormalizedCover d upperRadius)
    (faces : ∀ s∈annularFaces, ∃ f : VoronoiFace d, f.val=s.map F.labels.toEmbedding)
    (hdeg : ∀ i, 6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (F.labels (deep i))).card) : ContactEdges C := by
  have hk : known⊆pull F.labels d := by
    intro e he
    obtain ⟨s,hs,hes⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hsub,hsize⟩ := Finset.mem_powersetCard.mp hes
    obtain ⟨f,hf⟩ := faces s hs
    apply (pull_mem _ _).mpr
    apply (mem_voronoiEdges_iff d _).mpr
    refine ⟨by simpa using hsize, f.witness,?_⟩
    intro j hj
    apply f.witness_mem hn.no_three_collinear
    rw [hf]
    obtain ⟨k,hke,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map_of_mem _ (hsub hke)
  refine ⟨⟨F.sixteen,index.trans F.labels,F.frame,?_⟩,?_⟩
  · intro i v hv
    have h : F.labels (rank v) ∈ ({F.labels (outer i),F.labels (outer (succ16 i))}:Finset _) := by
      rcases rim i v hv with he|he <;> simp [he]
    rw [F.ends i] at h
    change F.labels (rank v)=_ ∨ F.labels (rank v)=_
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  · have edge {a b : Fin 28} (h : {rank a,rank b}∈known ∨ DD (rank a) (rank b)) :
        VoronoiAdjacent d (F.labels (rank a)) (F.labels (rank b)) := by
      rcases h with h|⟨i,j,hi,hj,hh⟩
      · exact (pull_pair _ _ _).mp (hk h)
      · rw [hi,hj]
        exact deep_complete F.labels hn F.sixteen hk hdeg hh
    intro k
    exact ⟨edge (requirements k).1,edge (requirements k).2.1,edge (requirements k).2.2⟩

end
end DiskCovering.N28.Lower.B16.CandidateEdges
