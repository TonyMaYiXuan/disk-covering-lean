module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchMesh

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchSets
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDispatch DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePlacement DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchMesh
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRingExit DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m}

/-- A finite placement together with its original rim, actual pendant and orientation. -/
structure Installation (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    {p x : Fin M.diagram.m} (A : Leaf M p x) where
  size : P.size=9
  roles : Roles M.diagram (p:=p) (x:=x)
  i : Fin P.size
  band : Band M P roles 8 i
  k : Fin 4
  r : Bool
  back : Bool
  picks : List Pick
  kind : allocation k r=[roles.l,roles.q,roles.r]
  mark : leafMask k r=band.leafMask
  chosen : Readout k r (word M P roles i band) back picks

namespace Installation
variable {A : Leaf M p x} (Q : Installation M P A)

abbrev pattern := patch Q.k Q.picks
abbrev localToRaw := physical Q.k Q.picks Q.back
abbrev rawToSite := name M P Q.roles Q.i
abbrev verts := vertices Q.localToRaw
abbrev face := actualFace M P Q.roles Q.i Q.band A.boundary Q.k Q.r Q.back Q.picks Q.kind Q.mark Q.chosen
abbrev atlas := chart M P Q.roles Q.i Q.band A.boundary Q.k Q.r Q.back Q.picks Q.kind Q.mark Q.chosen
abbrev active := selected Q.pattern
abbrev rowStar := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star Q.pattern
abbrev rowUnion := unionFaces Q.pattern
abbrev insideL := (bridges Q.k).1
abbrev insideR := (bridges Q.k).2
abbrev outsideL := (wing Q.pattern).getD 0 default
abbrev outsideR := (wing Q.pattern).getD 1 default

theorem atSite (t : Triangle) (h : t∈Q.active) : (Q.face t).val=(Q.verts t).image Q.rawToSite :=
  (face_at M P Q.roles Q.i Q.band A.boundary Q.k Q.r Q.back Q.picks Q.kind Q.mark Q.chosen t h).1

theorem bounds {t : Triangle} (h : t∈Q.active) {n : ℕ} (hn : n∈Q.verts t) : n∈Set.Ico 17 44:=by
  have raw := (Q.chosen.rows t h).1
  simp only [verts,vertices,Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with e|e|e
  · simpa only [e,Set.mem_Ico] using (raw t.1 (by simp [slots])).2.2
  · simpa only [e,Set.mem_Ico] using (raw t.2.1 (by simp [slots])).2.2
  · simpa only [e,Set.mem_Ico] using (raw t.2.2 (by simp [slots])).2.2

theorem back_label {t : Triangle} (h : t∈Q.active) {n : ℕ} (range : n∈Set.Ico 17 44) :
    Q.rawToSite n∈(Q.face t).val ↔ n∈Q.verts t:=by
  rw [Q.atSite t h]
  constructor
  · intro mem
    obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp mem
    exact (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNames.injective M P A Q.roles Q.i Q.size (Q.bounds h hj) range eq) ▸ hj
  · exact fun mem=>Finset.mem_image.mpr ⟨n,mem,rfl⟩

theorem leafAt {t : Triangle} (h : t∈Q.active) : x∈(Q.face t).val ↔ 43∈Q.verts t:=
  Q.back_label h (by decide : 43∈Set.Ico 17 44)

theorem cancel {s t : Triangle} (hs : s∈Q.active) (ht : t∈Q.active)
    (eq : Q.face s=Q.face t) : Q.verts s=Q.verts t:=by
  ext n
  constructor
  · intro mem
    exact (Q.back_label ht (Q.bounds hs mem)).mp (eq ▸ (Q.back_label hs (Q.bounds hs mem)).mpr mem)
  · intro mem
    exact (Q.back_label hs (Q.bounds ht mem)).mp (eq.symm ▸ (Q.back_label ht (Q.bounds ht mem)).mpr mem)

theorem unique (ts : List Triangle) (sub : ∀t∈ts,t∈Q.active)
    (codes : (ts.map Q.verts).Nodup) : (ts.map Q.face).Nodup:=by
  induction ts with
  | nil=>simp
  | cons t ts ih=>
    simp only [List.map_cons,List.nodup_cons] at codes ⊢
    refine ⟨?_,ih (fun s hs=>sub s (List.mem_cons_of_mem _ hs)) codes.2⟩
    intro bad
    obtain ⟨s,hs,eq⟩:=List.mem_map.mp bad
    have e:=Q.cancel (sub _ (List.mem_cons_of_mem _ hs)) (sub _ List.mem_cons_self) eq
    exact codes.1 (List.mem_map.mpr ⟨s,hs,e⟩)

theorem subsets : (∀t∈Q.rowStar,t∈Q.active) ∧ (∀t∈Q.rowUnion,t∈Q.active) ∧
    Q.insideL∈Q.active ∧ Q.insideR∈Q.active ∧ Q.outsideL∈Q.active ∧ Q.outsideR∈Q.active:=by
  refine ⟨fun t h=>Q.chosen.used t (by simp [h]),fun t h=>Q.chosen.used t (by simp [h]),?_,?_,?_,?_⟩
  all_goals (apply Q.chosen.used; simp)

theorem completeStar : DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatternBill.keep D Q.face Q.rowStar=B16.StarFaceGeometry.star M.diagram.center x:=by
  apply Finset.eq_of_subset_of_card_le
  · intro F h
    obtain ⟨t,mem,eq⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
    subst F
    exact (mem_star _ _).mpr ((Q.leafAt (Q.subsets.1 t mem)).mpr (Q.chosen.starOn t mem))
  · rw [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatternBill.keep,List.toFinset_card_of_nodup (Q.unique _ Q.subsets.1 Q.chosen.uniqueStar),
        List.length_map,star_card M.diagram.normalizedCover (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp A.leaf.leaf_mem)]
    have deg:=Q.chosen.degree
    rw [Q.kind,Q.mark] at deg
    exact le_of_eq (Q.band.degree.trans deg.symm)

theorem across {s t : Triangle} (hs : s∈Q.active) (ht : t∈Q.active) (leaf : 43∈Q.verts s)
    (opposite : (Q.verts s).erase 43⊆Q.verts t) : Leaf.FlankPrices.Across D x (Q.face s) (Q.face t):=by
  refine ⟨(Q.leafAt hs).mpr leaf,?_⟩
  intro v member ne
  rw [Q.atSite s hs] at member
  obtain ⟨n,nm,rfl⟩:=Finset.mem_image.mp member
  have diff : n≠43:=by intro e;subst n;exact ne (leaf_name M P Q.roles Q.i)
  exact (Q.back_label ht (Q.bounds hs nm)).mpr (opposite (Finset.mem_erase.mpr ⟨diff,nm⟩))

def sides : Sides D x :=
  let ⟨_,_,h₁,h₂,h₃,h₄⟩:=Q.subsets
  ⟨Q.face Q.outsideL,Q.face Q.outsideR,Q.face Q.insideL,Q.face Q.insideR,
    fun e=>Q.chosen.separated (Q.cancel h₁ h₂ e),
    Q.across h₁ h₃ Q.chosen.leafLeft Q.chosen.left,Q.across h₂ h₄ Q.chosen.leafRight Q.chosen.right,
    fun e=>Q.chosen.outerLeft ((Q.leafAt h₃).mp e),fun e=>Q.chosen.outerRight ((Q.leafAt h₄).mp e),
    fun e=>Q.chosen.ends (Q.cancel h₃ h₄ e)⟩

private theorem two {α : Type} [Inhabited α] (l : List α) (h : l.length=2) :
    l=[l.getD 0 default,l.getD 1 default]:=by
  obtain _|⟨a,l⟩:=l
  · simp at h
  obtain _|⟨b,l⟩:=l
  · simp at h
  obtain _|⟨c,l⟩:=l
  · rfl
  · simp at h

theorem completeUnion : DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatternBill.keep D Q.face Q.rowUnion=entire D Q.sides:=by
  have rest:=two (wing Q.pattern) Q.chosen.wingLen
  change ((Q.rowStar++wing Q.pattern).map Q.face).toFinset=_
  conv_lhs => rw [rest]
  simp only [List.map_append,List.toFinset_append,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
  change DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatternBill.keep D Q.face Q.rowStar∪{Q.face Q.outsideL,Q.face Q.outsideR}=_
  rw [Q.completeStar]
  ext f
  simp [entire,sides,or_comm,or_left_comm]

theorem offCore (ts : List Triangle) (sub : ∀t∈ts,t∈Q.active) :
    Disjoint (DiskCovering.N30.Lower.B17.Leaf.core M) (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatternBill.keep D Q.face ts):=by
  apply Finset.disjoint_left.mpr
  intro F central used
  obtain ⟨t,tm,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp used)
  have inAll:=sub t tm
  obtain ⟨n,inT,small⟩:=(Q.chosen.rows t inAll).2.1
  have has : Q.localToRaw n∈Q.verts t:=by
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at inT
    rcases inT with rfl|rfl|rfl <;> simp [verts,vertices]
  have mem:=(Q.back_label inAll (Q.bounds inAll has)).mpr has
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNames.owner_out M P Q.roles Q.i _ small ((Finset.mem_filter.mp central).2 mem)

end Installation
end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchSets
