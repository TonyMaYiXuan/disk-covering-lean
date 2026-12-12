module

public import DiskCovering.N30.Lower.B16.Individual.WordSymmetry
meta import DiskCovering.N30.Lower.B16.Individual.WordSymmetry
public import DiskCovering.N30.Lower.B16.OneEar.Block000
meta import DiskCovering.N30.Lower.B16.OneEar.Block000
public import DiskCovering.N30.Lower.B17.Base16.Geometry002
meta import DiskCovering.N30.Lower.B17.Base16.Geometry002
public import DiskCovering.N30.Lower.B17.Base16.Geometry013
meta import DiskCovering.N30.Lower.B17.Base16.Geometry013
public import DiskCovering.N30.Lower.B17.Base16.Geometry023
meta import DiskCovering.N30.Lower.B17.Base16.Geometry023
public import DiskCovering.N30.Lower.B17.Base16.Geometry024
meta import DiskCovering.N30.Lower.B17.Base16.Geometry024
public import DiskCovering.N30.Lower.B17.Base16.Geometry025
meta import DiskCovering.N30.Lower.B17.Base16.Geometry025
public import DiskCovering.N30.Lower.B17.Base16.Geometry027
meta import DiskCovering.N30.Lower.B17.Base16.Geometry027
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Transport
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Transport
public import DiskCovering.N30.Lower.Candidate.All
meta import DiskCovering.N30.Lower.Candidate.All
meta import DiskCovering.N30.Lower.Candidate.Angles.VoronoiExit
meta import DiskCovering.N30.Lower.Candidate.Embeddings.Exit
public import DiskCovering.N30.Lower.Classification.OwnerRealizations
meta import DiskCovering.N30.Lower.Classification.OwnerRealizations
public import Mathlib.Logic.Equiv.Fintype
public import Std.Data.HashMap.Basic

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.CandidateRows
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Candidate Candidate.Embeddings Candidate.Angles Candidate.Angles.DataShards Candidate.Bernstein Candidate.Stress Candidate.Force.Stress
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.OwnerRealizations Classification.B16Profile.SixteenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius)

/-- The source list is interpreted in one physical site labelling. Its
sixteen actual owners are allowed either cyclic orientation and any start. -/
structure Original (hb : D.B=16) (r : Candidate.Embeddings.Row) where
  labels : Fin 30 ≃ Fin D.m
  start : Fin 16
  reverse : Bool
  owners : ∀ j : Fin 16,labels (boundarySite j)=D.boundary.owner ((PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm start reverse j).cast hb.symm)
  faces : ∀ f∈r.originalFaces,∃ F : D.Face,∀ i : Fin 30,inFace i f → labels i∈F.val

private theorem sorted (v a b c : ℕ) :
    (v=(sortFace a b c).1 ∨ v=(sortFace a b c).2.1 ∨ v=(sortFace a b c).2.2) ↔ v=a ∨ v=b ∨ v=c := by
  dsimp [sortFace]
  omega

private theorem dihedral (s u : Fin 16) (f g : Bool) :
    ∃ (t : Fin 16) (b : Bool),∀ i,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm u g i)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s f i := by
  cases f <;> cases g
  · exact ⟨s-u,false,fun i=>by dsimp [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm];abel⟩
  · exact ⟨s+u,true,fun i=>by dsimp [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm];abel⟩
  · exact ⟨s+u,true,fun i=>by dsimp [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm];abel⟩
  · exact ⟨s-u,false,fun i=>by dsimp [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm];abel⟩

private theorem perm_bij (s : Fin 16) (b : Bool) : Function.Bijective (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b) := by
  cases b
  · exact (Equiv.addLeft s).bijective
  · refine ⟨?_,fun a=>⟨s-a,by dsimp [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm];abel⟩⟩
    intro a c eq
    change s-a=s-c at eq
    calc
      a=s-(s-a) := by abel
      _=s-(s-c) := congrArg (fun v : Fin 16=>s-v) eq
      _=c := by abel

private theorem row_order {r : Candidate.Embeddings.Row} (h : Valid r) :
    ∃ (u : Fin 16) (g : Bool),∀ i,r.vertexMap h (boundarySite i)=boundarySite (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm u g i) := by
  obtain ⟨u,forward|back⟩:=h.2.2.2.1
  · exact ⟨u,false,fun i=>Fin.ext (forward i)⟩
  · refine ⟨u,true,fun i=>Fin.ext ?_⟩
    have diff : ∀ (a b : Fin 16),(a.val+16-b.val)%16=(a-b).val:=by decide +kernel
    exact (back i).trans (diff u i)

def orderedAngle (p : Fin 16→ℝ) : Anchor→ℝ := fun i=>2*Real.pi*p i
private theorem gap_angle (p : Fin 16→ℝ) (i : Fin 16) :
    cyclicGap (orderedAngle p) i=2*Real.pi*Classification.B16Profile.PathNet.SixteenProfile.Net.gap p i := by
  have wrap : ∀ a : Fin 16,(a+1<a) ↔ a.val=15:=by decide +kernel
  by_cases last : i.val=15 <;> simp [cyclicGap,orderedAngle,Classification.B16Profile.PathNet.SixteenProfile.Net.gap,wrap,last] <;> ring

/-- The forty-two stored labels give a bijection onto the actual faces.
On each face both directions of the vertex incidence are recovered. -/
structure CompleteIncidence {hb : D.B=16} {r : Candidate.Embeddings.Row} (O : Original D hb r) where
  face : Fin r.originalFaces.length ≃ D.Face
  vertices : ∀ i v,O.labels v∈(face i).val ↔ inFace v (r.originalFaces.get i)

private theorem exact_vertices {hb : D.B=16} {r : Candidate.Embeddings.Row} (O : Original D hb r)
    (f : Face) (G : D.Face) (h : f.1<f.2.1 ∧ f.2.1<f.2.2 ∧ f.2.2<30)
    (owns : ∀ j,inFace j f → O.labels j∈G.val) (j : Fin 30) :
    O.labels j∈G.val ↔ inFace j f := by
  let x : Fin 30:=⟨f.1,by omega⟩
  let y : Fin 30:=⟨f.2.1,by omega⟩
  let z : Fin 30:=⟨f.2.2,h.2.2⟩
  have xy : x≠y:=fun e=>(Nat.ne_of_lt h.1) (congrArg Fin.val e)
  have xz : x≠z:=fun e=>(Nat.ne_of_lt (h.1.trans h.2.1)) (congrArg Fin.val e)
  have yz : y≠z:=fun e=>(Nat.ne_of_lt h.2.1) (congrArg Fin.val e)
  have same:=G.eq_three_members (O.labels.injective.ne xy) (O.labels.injective.ne xz)
    (O.labels.injective.ne yz) (owns x (Or.inl rfl)) (owns y (Or.inr (Or.inl rfl))) (owns z (Or.inr (Or.inr rfl)))
  rw [same]
  simp only [Finset.mem_insert,Finset.mem_singleton,EmbeddingLike.apply_eq_iff_eq,
    Fin.ext_iff,inFace,x,y,z]

private theorem sorted_sites {f g : Face}
    (hf : f.1<f.2.1 ∧ f.2.1<f.2.2 ∧ f.2.2<30)
    (hg : g.1<g.2.1 ∧ g.2.1<g.2.2 ∧ g.2.2<30)
    (eqn : ∀ j : Fin 30,inFace j f ↔ inFace j g) : f=g := by
  rcases f with ⟨a,b,c⟩
  rcases g with ⟨x,y,z⟩
  change a<b ∧ b<c ∧ c<30 at hf
  change x<y ∧ y<z ∧ z<30 at hg
  have mem (i : ℕ) (hi : i<30) : (i=a ∨ i=b ∨ i=c) ↔ (i=x ∨ i=y ∨ i=z):=eqn ⟨i,hi⟩
  have ha:=(mem a (by omega)).mp (Or.inl rfl)
  have hb:=(mem b (by omega)).mp (Or.inr (Or.inl rfl))
  have hc:=(mem c (by omega)).mp (Or.inr (Or.inr rfl))
  have hx:=(mem x (by omega)).mpr (Or.inl rfl)
  have hy:=(mem y (by omega)).mpr (Or.inr (Or.inl rfl))
  have hz:=(mem z (by omega)).mpr (Or.inr (Or.inr rfl))
  exact Prod.ext (by omega) (Prod.ext (by dsimp;omega) (by dsimp;omega))

theorem complete_incidence {hb : D.B=16} {r : Candidate.Embeddings.Row} (hr : r∈allRows) (O : Original D hb r) :
    Nonempty (CompleteIncidence D O) := by
  let h:=allRows_valid r hr
  let f:=r.originalFaces.get
  have present (i : Fin r.originalFaces.length) : f i∈r.originalFaces:=List.get_mem _ _
  have sorted₃ (i : Fin r.originalFaces.length) : (f i).1<(f i).2.1 ∧
      (f i).2.1<(f i).2.2 ∧ (f i).2.2<30:=by
    obtain ⟨ab,bc,lt,_⟩:=h.2.2.2.2.2.2.2.2 _ (present i)
    exact ⟨ab,bc,lt⟩
  choose pick contains using fun i : Fin r.originalFaces.length=>O.faces _ (present i)
  have both (i : Fin r.originalFaces.length) (j : Fin 30) :
      O.labels j∈(pick i).val ↔ inFace j (f i):=exact_vertices D O _ _ (sorted₃ i) (contains i) j
  have inj : Function.Injective pick:=by
    intro i j same
    apply h.2.2.2.2.2.2.2.1.injective_get
    apply sorted_sites (sorted₃ i) (sorted₃ j)
    intro x
    rw [←both i x,←both j x,same]
  have nv : 30=D.m:=by simpa only [Fintype.card_fin] using Fintype.card_congr O.labels
  have nf:=(diagram_faces D).2
  have ct : Fintype.card (Fin r.originalFaces.length)=Fintype.card D.Face:=by
    rw [Fintype.card_fin,Fintype.card_coe]
    have nr:=h.2.2.2.2.2.2.1
    change r.originalFaces.length=D.faces.card
    omega
  exact ⟨⟨Equiv.ofBijective pick ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,ct⟩),both⟩⟩

def ambient {hb : D.B=16} {r : Candidate.Embeddings.Row} (h : Valid r) (O : Original D hb r) : Fin 30 ≃ Fin D.m :=
  (Equiv.ofBijective (r.vertexMap h) (r.vertexMap_bijective h)).symm.trans O.labels

private theorem allowed_pair (r : Candidate.Embeddings.Row) (f : Face) (mapped : mappedEdges r f=true)
    (a b : ℕ) (ha : a=f.1 ∨ a=f.2.1 ∨ a=f.2.2) (hb : b=f.1 ∨ b=f.2.1 ∨ b=f.2.2)
    (different : a≠b) : allowed (r.label a) (r.label b)=true := by
  simp only [mappedEdges,Bool.and_eq_true] at mapped
  have ab := mapped.1.1
  have ac := mapped.1.2
  have bc := mapped.2
  have flip (u v : ℕ) : allowed u v=allowed v u:=by simp only [allowed,min_comm u v,max_comm u v]
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact (different rfl).elim | exact ab | exact ac | exact bc |
      exact (flip _ _).trans ab | exact (flip _ _).trans ac | exact (flip _ _).trans bc

/-- Every original Voronoi edge belongs to a stored face, so its two
images form an allowed edge of the candidate graph. This is valid for
both cyclic orientations of the actual owners. -/
theorem physical_edges {hb : D.B=16} {r : Candidate.Embeddings.Row} (hr : r∈allRows) (O : Original D hb r) :
    PhysicalEdges D (ambient D (allRows_valid r hr) O) := by
  let h:=allRows_valid r hr
  let e:=Equiv.ofBijective (r.vertexMap h) (r.vertexMap_bijective h)
  let E:=ambient D h O
  obtain ⟨T⟩:=complete_incidence D hr O
  intro a b hab edge
  let q : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge D.center:=⟨{E a,E b},edge⟩
  obtain ⟨G,src,dst⟩:=DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face D.normalizedCover D.rho_half q
  obtain ⟨i,rfl⟩:=T.face.surjective G
  have all (j : Fin 30) (hj : E j∈q.val) : inFace (e.symm j) (r.originalFaces.get i):=by
    apply (T.vertices i _).mp
    rcases (q.mem_iff _).mp hj with same|same
    · exact same.symm ▸ src
    · exact same.symm ▸ dst
  have ma:=all a (by simp [q])
  have mb:=all b (by simp [q])
  have mapped:=(h.2.2.2.2.2.2.2.2 _ (List.get_mem _ i)).2.2.2
  have price:=allowed_pair r _ mapped _ _ ma mb (fun eqn=>hab (e.symm.injective (Fin.ext eqn)))
  have name (j : Fin 30) : r.label (e.symm j).val=j.val:=congrArg Fin.val (e.apply_symm_apply j)
  simpa only [name] using price

theorem fixed_order_excluded {hb : D.B=16} {r : Candidate.Embeddings.Row} (hr : r∈allRows) (O : Original D hb r)
    (order : OwnerOrder D (ambient D (allRows_valid r hr) O) hb) : False :=
  D.rho_lt.not_ge (complete_angle_exit_of_edges D _ hb order (physical_edges D hr O))

/-- The physical candidate obstruction only needs inclusion of the actual edges.
The sixteen original owners may be presented with an arbitrary origin and orientation. -/
theorem no_dihedral_embedding (hb : D.B=16) (label : Fin 30≃Fin D.m) (t : Fin 16) (b : Bool)
    (own : ∀ j : Fin 16,label (boundarySite j)=D.boundary.owner ((PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b j).cast hb.symm)) :
    ¬PhysicalEdges D label := by
  intro edges
  let s:=if b then t-1 else t
  let p:=Classification.OwnerRealizations.turn D (k:=15) hb
  let p₁:=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.moved s b p
  let c:=fun v=>PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.center (label v))
  have delta (j : Fin 16) : cyclicGap (orderedAngle p₁) j=
      2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) ((PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.sourceGap s b j+1).cast hb.symm):=by
    rw [gap_angle,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.paid_gap]
    exact congrArg (fun v=>2*Real.pi*v) (Classification.OwnerRealizations.gap_eq_arc D (k:=15) hb (by decide) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.sourceGap s b j))
  have anchor (j : Fin 16) : polar (orderedAngle p₁ j)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.boundary.switch ((PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j).cast hb.symm)):=
    (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.moved_circle s b p j).symm
  have ends (j : Fin 16) :
      (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b j=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j ∧ PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b (j+1)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j+1) ∨
      (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b j=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j+1 ∧ PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b (j+1)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j):=by
    cases b
    · left;exact ⟨rfl,by dsimp [s,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm];abel⟩
    · right;constructor <;> (dsimp [s,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm]; abel)
  have rim : Rim c (orderedAngle p₁) D.rho:=by
    intro j
    let k:=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j
    have step : D.boundary.next (k.cast hb.symm)=(k+1).cast hb.symm:=next_index D hb k
    have bef:=Classification.OwnerRealizations.Incident.bound (Incident.before (D:=D) (k.cast hb.symm))
    have aft:=Classification.OwnerRealizations.Incident.bound (Incident.after (D:=D) (k.cast hb.symm))
    change sqDist (D.boundary.switch _) (D.center (D.boundary.owner _))≤_ at bef aft
    rw [step] at aft
    rw [sqDist_swap] at bef aft
    simp only [c,anchor,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror_distance,own]
    rcases ends j with ⟨a,d⟩|⟨a,d⟩
    · rw [a,d]; exact ⟨bef,aft⟩
    · rw [a,d]; exact ⟨aft,bef⟩
  let index:=fun j : Fin 16=>(PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j).cast hb.symm
  have imageEdge (j : Fin 16) : (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.boundary) (index j)=(rimSet j).map label.toEmbedding:=by
    let a:=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j
    have step : D.boundary.next (a.cast hb.symm)=(a+1).cast hb.symm:=next_index D hb a
    change {D.boundary.owner (a.cast hb.symm),D.boundary.owner (D.boundary.next (a.cast hb.symm))}=
      ({boundarySite j,boundarySite (j+1)} : Finset _).map label.toEmbedding
    rw [step,Finset.map_insert,Finset.map_singleton]
    change _={label (boundarySite j),label (boundarySite (j+1))}
    rw [own,own]
    rcases ends j with ⟨lo,hi⟩|⟨lo,hi⟩
    · rw [lo,hi]
    · rw [lo,hi];exact Finset.pair_comm _ _
  have cycle (i : Fin 80) : physicalEdge D label i∈(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) ↔ ∃ j : Anchor,edgeSet i=rimSet j:=by
    constructor
    · intro belongs
      obtain ⟨k,_,eq⟩:=Finset.mem_image.mp belongs
      obtain ⟨j,atK⟩:=(perm_bij s b).2 (k.cast hb)
      have same : index j=k:=Fin.ext (by simpa only [index,Fin.val_cast] using congrArg Fin.val atK)
      rw [←same,imageEdge] at eq
      exact ⟨j,Finset.map_injective _ eq.symm⟩
    · rintro ⟨j,eq⟩
      exact Finset.mem_image.mpr ⟨index j,Finset.mem_univ _,by rw [imageEdge,physicalEdge,eq]⟩
  apply D.rho_lt.not_ge
  apply complete_angle_cech_exit c (orderedAngle p₁) D.rho D.radius_nonneg
    (fun j=>by rw [delta];exact mul_nonneg (by positivity) ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le)
    (fun j=>by rw [delta];exact physical_gap_cap D (D.rho_lt.trans radius_lt_upperRadius).le _)
    rim (actualChain D label) (actual_boundary_on_cycle D label hb cycle edges)
  intro j hj
  obtain ⟨p,legs⟩:=chain_support D label j hj
  exact ⟨PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b p,fun i hi=>by simpa only [c,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror_distance] using legs i hi⟩

/-- Every dihedral candidate labelling of a strict cover has a specific original
Voronoi edge outside the eighty allowed pairs. -/
theorem forbidden_edge (hb : D.B=16) (label : Fin 30≃Fin D.m) (t : Fin 16) (b : Bool)
    (own : ∀ j : Fin 16,label (boundarySite j)=D.boundary.owner ((PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b j).cast hb.symm)) :
    ∃ a b : Fin 30,a≠b ∧ {label a,label b}∈voronoiEdges D.center ∧ allowed a.val b.val=false := by
  by_contra fail
  apply no_dihedral_embedding D hb label t b own
  intro a c diff edge
  cases found : allowed a.val c.val
  · exact (fail ⟨a,c,diff,edge,found⟩).elim
  · rfl

theorem excluded {hb : D.B=16} {r : Candidate.Embeddings.Row} (hr : r∈allRows) (O : Original D hb r) : False := by
  let h:=allRows_valid r hr
  let e:=Equiv.ofBijective (r.vertexMap h) (r.vertexMap_bijective h)
  let label:=e.symm.trans O.labels
  by_cases ordered : OwnerOrder D label hb
  · exact fixed_order_excluded D hr O ordered
  obtain ⟨u,g,inner⟩:=row_order h
  obtain ⟨t,b,comp⟩:=dihedral O.start u O.reverse g
  have own (j : Fin 16) : label (boundarySite j)=D.boundary.owner ((PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b j).cast hb.symm):=by
    obtain ⟨i,rfl⟩:=(perm_bij u g).2 j
    have v : e (boundarySite i)=boundarySite (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm u g i):=inner i
    simp only [label,Equiv.trans_apply,←v,Equiv.symm_apply_apply,O.owners,comp]
  let s:=if b then t-1 else t
  let p:=Classification.OwnerRealizations.turn D (k:=15) hb
  let p₁:=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.moved s b p
  let c:=fun v=>PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.center (label v))
  have delta (j : Fin 16) : cyclicGap (orderedAngle p₁) j=
      2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) ((PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.sourceGap s b j+1).cast hb.symm):=by
    rw [gap_angle,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.paid_gap]
    exact congrArg (fun v=>2*Real.pi*v) (Classification.OwnerRealizations.gap_eq_arc D (k:=15) hb (by decide) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.sourceGap s b j))
  have anchor (j : Fin 16) : polar (orderedAngle p₁ j)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.boundary.switch ((PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j).cast hb.symm)):=
    (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.moved_circle s b p j).symm
  have ends (j : Fin 16) :
      (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b j=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j ∧ PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b (j+1)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j+1) ∨
      (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b j=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j+1 ∧ PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b (j+1)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j):=by
    cases b
    · left;exact ⟨rfl,by dsimp [s,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm];abel⟩
    · right;constructor <;> (dsimp [s,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm]; abel)
  have rim : Rim c (orderedAngle p₁) D.rho:=by
    intro j
    let k:=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm s b j
    have step : D.boundary.next (k.cast hb.symm)=(k+1).cast hb.symm:=next_index D hb k
    have bef:=Classification.OwnerRealizations.Incident.bound (Incident.before (D:=D) (k.cast hb.symm))
    have aft:=Classification.OwnerRealizations.Incident.bound (Incident.after (D:=D) (k.cast hb.symm))
    change sqDist (D.boundary.switch _) (D.center (D.boundary.owner _))≤_ at bef aft
    rw [step] at aft
    rw [sqDist_swap] at bef aft
    simp only [c,anchor,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror_distance,own]
    rcases ends j with ⟨a,d⟩|⟨a,d⟩
    · rw [a,d]; exact ⟨bef,aft⟩
    · rw [a,d]; exact ⟨aft,bef⟩
  apply D.rho_lt.not_ge
  apply installed_exit hr c (orderedAngle p₁) D.rho D.radius_nonneg
    (fun j=>by rw [delta];exact mul_nonneg (by positivity) ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le)
    (fun j=>by rw [delta];exact physical_gap_cap D (D.rho_lt.trans radius_lt_upperRadius).le _) rim
  intro f hf
  obtain ⟨F,physical⟩:=O.faces f hf
  obtain ⟨ha,hb',hc,_⟩:=h.2.2.2.2.2.2.2.2 f hf
  have bounds (v : ℕ) (hv : v=f.1 ∨ v=f.2.1 ∨ v=f.2.2) : v<30:=by rcases hv with rfl|rfl|rfl <;> omega
  refine ⟨PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.witness F),?_⟩
  intro i hi
  have translated:= (sorted i.val (r.label f.1) (r.label f.2.1) (r.label f.2.2)).mp hi
  have get (j : ℕ) (hj : j=f.1 ∨ j=f.2.1 ∨ j=f.2.2) (map : i.val=r.label j) :
      sqDist (c i) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.witness F))≤D.rho^2:=by
    let a : Fin 30:=⟨j,bounds j hj⟩
    have eq : e a=i:=Fin.ext map.symm
    have inF:=physical a hj
    have bound:=Classification.OwnerRealizations.Incident.bound (Incident.face (D:=D) F (O.labels a) inF)
    change sqDist (D.witness F) (D.center (O.labels a))≤D.rho^2 at bound
    rw [←eq]
    change sqDist (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.center (O.labels (e.symm (e a))))) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.witness F))≤_
    rw [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror_distance,e.symm_apply_apply,sqDist_swap];exact bound
  rcases translated with a|a|a
  · exact get _ (Or.inl rfl) a
  · exact get _ (Or.inr (Or.inl rfl)) a
  · exact get _ (Or.inr (Or.inr rfl)) a

section PhysicalSource
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B16.Individual (receiver prefixSum)
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns Individual.OriginalPlacement

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center)

def shellSlot (i : Fin 10) : Fin 30 := ⟨16+i.val,by have := i.isLt;omega⟩

def slot : Fin 16 ⊕ Fin 10 → Fin 30 := Sum.elim boundarySite shellSlot

private theorem slot_injective : Function.Injective slot := by
  intro a b eqn
  cases a with
  | inl i =>
    cases b with
    | inl j => have e:=congrArg Fin.val eqn;exact congrArg Sum.inl (Fin.ext e)
    | inr j => have e:=congrArg Fin.val eqn;change i.val=16+j.val at e;have := i.isLt;omega
  | inr i =>
    cases b with
    | inl j => have e:=congrArg Fin.val eqn;change 16+i.val=j.val at e;have := j.isLt;omega
    | inr j =>
      have e:=congrArg Fin.val eqn
      change 16+i.val=16+j.val at e
      exact congrArg Sum.inr (Fin.ext (by omega))

def sites (hk : P.size=10) : Fin 16 ⊕ Fin 10 → Fin M.diagram.m :=
  Sum.elim (fun j=>M.diagram.boundary.owner (ix M P j.val)) (fun i=>P.vertex (i.cast hk.symm))

private theorem sites_injective (hb : M.diagram.B=16) (hk : P.size=10) : Function.Injective (sites M P hk) := by
  let D:=M.diagram
  have separate (j : Fin 16) (i : Fin 10) : D.boundary.owner (ix M P j.val)≠P.vertex (i.cast hk.symm) := by
    intro e
    have inside := originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem (i.cast hk.symm))).1
    exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp inside (e ▸ D.boundary.owner_boundary _)
  intro a b e
  cases a with
  | inl j =>
    cases b with
    | inr i => exact (separate j i e).elim
    | inl k =>
      have same:=D.owner_injective e
      change ix M P j.val=ix M P k.val at same
      rw [turn M hb P,turn M hb P] at same
      exact congrArg Sum.inl (add_left_cancel ((finCongr hb.symm).injective same))
  | inr i =>
    cases b with
    | inl j => exact (separate j i e.symm).elim
    | inr t =>
      have same:=P.vertex.injective e
      exact congrArg Sum.inr ((finCongr hk.symm).injective same)

/-- Owners and shell vertices are fixed on the actual cycle. Choosing the
four residual labels is the sole freedom in this original 30-site chart. -/
structure Frame (hk : P.size=10) where
  labels : Fin 30 ≃ Fin M.diagram.m
  owner : ∀ j : Fin 16, labels (boundarySite j)=M.diagram.boundary.owner (ix M P j.val)
  shell : ∀ i : Fin 10, labels (shellSlot i)=P.vertex (i.cast hk.symm)

theorem frame_exists (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hk : P.size=10) : Nonempty (Frame M P hk) := by
  let u:=finCongr hm.symm
  obtain ⟨t,applyAt⟩:=Equiv.Perm.exists_extending_pair (u ∘ slot) (sites M P hk)
    (u.injective.comp slot_injective) (sites_injective M P hb hk)
  exact ⟨⟨u.trans t,fun j=>applyAt (.inl j),fun i=>applyAt (.inr i)⟩⟩

def soo (w : List ℕ) (j : Fin 16) : Face :=
  sortFace (boundarySite j).val (boundarySite (j+1)).val (16+receiver w j.val)

def sso (w : List ℕ) (i : Fin 10) : Face :=
  sortFace (shellSlot i).val (shellSlot (i+1)).val ((prefixSum w (i.val+1))%16)

def splitCheck (r : Candidate.Embeddings.Row) : Bool := r.originalFaces.all fun f=>
  decide (16≤f.1) || (List.finRange 16).any (fun j => decide (f=soo r.word j)) ||
    (List.finRange 10).any (fun i => decide (f=sso r.word i))

private theorem all_split : allRows.all splitCheck=true := by native_decide

private theorem ports {r : Candidate.Embeddings.Row} (hr : r∈allRows) {f : Face} (hf : f∈r.originalFaces) :
    16≤f.1 ∨ (∃ j,f=soo r.word j) ∨ ∃ i,f=sso r.word i := by
  have h:=List.all_eq_true.mp (List.all_eq_true.mp all_split _ hr) _ hf
  rcases Bool.or_eq_true_iff.mp h with h|s
  · rcases Bool.or_eq_true_iff.mp h with c|s
    · exact Or.inl (of_decide_eq_true c)
    · obtain ⟨j,_,e⟩:=List.any_eq_true.mp s
      exact Or.inr (Or.inl ⟨j,of_decide_eq_true e⟩)
  · obtain ⟨i,_,e⟩:=List.any_eq_true.mp s
    exact Or.inr (Or.inr ⟨i,of_decide_eq_true e⟩)

private theorem three {L : Fin 30 ≃ Fin M.diagram.m} {u v t : Fin 30} {A : M.diagram.Face}
    (x : L u∈A.val) (y : L v∈A.val) (z : L t∈A.val) :
    ∀ a,inFace a (sortFace u.val v.val t.val) → L a∈A.val := by
  intro a ha
  rcases (sorted _ _ _ _).mp ha with h|h|h
  · exact (Fin.ext h : a=u).symm ▸ x
  · exact (Fin.ext h : a=v).symm ▸ y
  · exact (Fin.ext h : a=t).symm ▸ z

def coreSlots (r : Candidate.Embeddings.Row) : Finset (Finset (Fin 30)) :=
  ((r.originalFaces.filter (fun f=>decide (16≤f.1))).toFinset).image (fun f =>
    Finset.univ.filter (fun j : Fin 30=>inFace j f))

def coreFaces {hk : P.size=10} (F : Frame M P hk) (r : Candidate.Embeddings.Row) : Finset (Finset (Fin M.diagram.m)) :=
  (coreSlots r).image (fun g=>g.image F.labels)

private theorem central_member (L : Fin 30 ≃ Fin M.diagram.m) (r : Candidate.Embeddings.Row) {f : Face}
    (hf : f∈r.originalFaces) (pure : 16≤f.1)
    (hit : (coreSlots r).image (fun G=>G.image L) ⊆
       DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) :
    ∃ A : M.diagram.Face,∀ a,inFace a f → L a∈A.val := by
  let I:=(Finset.univ.filter (fun a : Fin 30=>inFace a f)).image L
  have slotMem : (Finset.univ.filter (fun a : Fin 30=>inFace a f))∈coreSlots r :=
    Finset.mem_image.mpr ⟨f,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf,decide_eq_true pure⟩),rfl⟩
  have occurs : I∈(coreSlots r).image (fun G=>G.image L) := Finset.mem_image.mpr ⟨_,slotMem,rfl⟩
  refine ⟨⟨I,(Finset.mem_filter.mp (hit occurs)).1⟩,?_⟩
  intro a h
  exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

/-- Actual shell data supply all sixteen SOO and all ten SSO original faces.
Only the sixteen central faces enter the lookup in the original block. -/
theorem from_core (hb : M.diagram.B=16) (hk : P.size=10) (B : Bounded M P full)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) {r : Candidate.Embeddings.Row} (hr : r∈allRows)
    (word : r.word=sourceWord M P full) (F : Frame M P hk)
    (hit : coreFaces M P F r ⊆ DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) :
    Nonempty (Original M.diagram hb r) := by
  let D:=M.diagram
  let s:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb
  refine ⟨⟨F.labels,s,false,?_,?_⟩⟩
  · intro j
    simp only [F.owner,turn M hb P,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm,Bool.false_eq_true,ite_false,s]
  · intro f hf
    rcases ports hr hf with central|⟨j,rfl⟩|⟨i,rfl⟩
    · exact central_member M F.labels r hf central hit
    · have h:=coded_receiver M P full B zero j
      dsimp only at h
      rw [decode_source M P full B,←word] at h
      obtain ⟨small,first,second,mid⟩:=h
      let i : Fin 10:=⟨receiver r.word j.val,by omega⟩
      have shellEq : shellAt M P (receiver r.word j.val)=i.cast hk.symm := Fin.ext (Nat.mod_eq_of_lt small)
      let A:=Classification.BoundaryFacePrices.face D (ix M P j.val)
      have next : ix M P (j+1).val=D.boundary.next (ix M P j.val) :=
        (periodic M hb P (j.val+1)).trans (advance M P j.val)
      refine ⟨A,three M (u:=boundarySite j) (v:=boundarySite (j+1)) (t:=shellSlot i) ?_ ?_ ?_⟩
      · rw [F.owner];exact first
      · rw [F.owner,next];exact second
      · rw [F.shell,←shellEq];exact mid
    · let t:=i.cast hk.symm
      let a : Fin 16:=⟨(prefixSum r.word (i.val+1))%16,Nat.mod_lt _ (by decide)⟩
      have endpoint:=coded_support M P full B t
      rw [decode_source M P full B,←word] at endpoint
      have id : F.labels (boundarySite a)=P.support t := by
        rw [F.owner]
        exact (congrArg D.boundary.owner (periodic M hb P _)).trans endpoint.symm
      have succEq : (i+1).cast hk.symm=finRotate P.size t := by
        apply Fin.ext
        simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,t,hk]
      refine ⟨P.outsideFace t,three M (u:=shellSlot i) (v:=shellSlot (i+1)) (t:=boundarySite a) ?_ ?_ ?_⟩
      · rw [F.shell,P.outside_vertices];simp [t]
      · rw [F.shell,succEq,P.outside_vertices];simp
      · rw [id,P.outside_vertices];simp

theorem excluded_core (hb : M.diagram.B=16) (hk : P.size=10) (B : Bounded M P full)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) {r : Candidate.Embeddings.Row} (hr : r∈allRows)
    (word : r.word=sourceWord M P full) (F : Frame M P hk) :
    ¬coreFaces M P F r ⊆ DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) := by
  intro hit
  obtain ⟨actual⟩:=from_core M P full hb hk B zero hr word F hit
  exact excluded M.diagram hr actual

def sourceKeys : List (List ℕ × Finset (Finset (Fin 30))) :=
  allRows.map (fun r=>(r.word,coreSlots r))

def actualKey {hk : P.size=10} (F : Frame M P hk) : List ℕ × Finset (Finset (Fin 30)) :=
  (sourceWord M P full,(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).image
    (fun G=>G.image F.labels.symm))

/-- Direct lookup uses only the actual receiver word and the pullback of
the central faces under this same 30-site labelling. An accepted key
constructs its own candidate row and the 104-rod contradiction. -/
theorem physical_key_excluded (hb : M.diagram.B=16) (hk : P.size=10) (B : Bounded M P full)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (F : Frame M P hk) :
    actualKey M P full F∉sourceKeys := by
  intro member
  obtain ⟨r,hr,eqn⟩:=List.mem_map.mp member
  have word : r.word=sourceWord M P full:=congrArg Prod.fst eqn
  have labels : coreSlots r=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).image
      (fun G=>G.image F.labels.symm) := congrArg Prod.snd eqn
  apply excluded_core M P full hb hk B zero hr word F
  intro g hg
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hg
  rw [labels] at hu
  obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hu
  simpa [Finset.image_image,Function.comp_def] using hf

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Fin.NatCast

/-- Read the same owner circle and the same ten-shell boundary backwards.
There is no geometric reversal of the positive orientation of original faces. -/
structure BackwardFrame (hk : P.size=10) where
  labels : Fin 30 ≃ Fin M.diagram.m
  owner : ∀ j : Fin 16,labels (boundarySite j)=M.diagram.boundary.owner (ix M P (-j).val)
  shell : ∀ i : Fin 10,labels (shellSlot i)=P.vertex ((reflectIndex i).cast hk.symm)

def reverseSlot : Fin 16 ⊕ Fin 10 → Fin 16 ⊕ Fin 10 :=
  Sum.map (fun j : Fin 16=>-j) reflectIndex

private theorem reverseSlot_twice : Function.Involutive reverseSlot := by
  intro s
  cases s with
  | inl j=>simp [reverseSlot]
  | inr i=>simp [reverseSlot,reflectIndex_involutive i]

theorem backward_frame (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hk : P.size=10) :
    Nonempty (BackwardFrame M P hk) := by
  let u:=finCongr hm.symm
  obtain ⟨t,applyAt⟩:=Equiv.Perm.exists_extending_pair (u ∘ slot) (sites M P hk ∘ reverseSlot)
    (u.injective.comp slot_injective) ((sites_injective M P hb hk).comp reverseSlot_twice.injective)
  exact ⟨⟨u.trans t,fun j=>applyAt (.inl j),fun i=>applyAt (.inr i)⟩⟩

private theorem mirror_owner (j : Fin 16) : -j=reflectIndex j+1 ∧ -(j+1)=reflectIndex j := by
  revert j
  decide +kernel

private theorem reflected_port (w : List ℕ) (n : w.length=10) (total : w.sum=16) (i : Fin 10) :
    -(prefixSum w.reverse (i.val+1):Fin 16)=(prefixSum w ((reflectIndex (i+1)).val+1):Fin 16) := by
  let q:=i.cast n.symm
  have a : (reflectIndex (finRotate w.length q)).val=(reflectIndex (i+1)).val := by
    simp only [reflectIndex,finRotate_val,Fin.val_cast,q,n,Fin.val_add]; rfl
  have hsup : -(prefixSum w.reverse (q.val+1):Fin 16)=
      (prefixSum w ((reflectIndex (finRotate w.length q)).val+1):Fin 16) :=
    DiskCovering.N30.Lower.B16.Individual.WordSymmetry.reverse_support w total q
  simpa only [q,Fin.val_cast,a] using hsup

def backwardKey {hk : P.size=10} (F : BackwardFrame M P hk) : List ℕ × Finset (Finset (Fin 30)) :=
  ((sourceWord M P full).reverse,(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).image
    (fun G=>G.image F.labels.symm))

/-- The original SOO triangle at source switch j uses actual owners -j and
-(j+1). Every SSO subscription uses the original outside face of the reversed
shell edge, even when two consecutive supports coincide. -/
theorem backward_key_excluded (hb : M.diagram.B=16) (hk : P.size=10) (B : Bounded M P full)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (F : BackwardFrame M P hk) :
    backwardKey M P full F∉sourceKeys := by
  intro member
  obtain ⟨r,hr,record⟩:=List.mem_map.mp member
  let w:=sourceWord M P full
  have word : r.word=w.reverse:=congrArg Prod.fst record
  have n : w.length=10:=by simp [w,sourceWord,hk]
  have length : w.length=P.size := by simp [w,sourceWord]
  have total : w.sum=16:=by
    rw [←DiskCovering.N30.Lower.B16.Individual.WordSymmetry.prefix_all w,length]
    exact (source_prefix M P full _ le_rfl).trans (walked_total M P full B)
  have core := congrArg Prod.snd record
  change coreSlots r=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).image
    (fun G=>G.image F.labels.symm) at core
  have selected : (coreSlots r).image (fun G=>G.image F.labels) ⊆
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) := by
    intro g hg
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hg
    rw [core] at hu
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hu
    simpa [Finset.image_image,Function.comp_def] using hf
  apply excluded M.diagram (hb:=hb) hr
  refine ⟨F.labels,(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb,true,?_,?_⟩
  · intro j
    rw [F.owner,turn M hb P]
    simp [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm,sub_eq_add_neg]
  · intro f hf
    rcases ports hr hf with pure|⟨j,rfl⟩|⟨i,rfl⟩
    · exact central_member M F.labels r hf pure selected
    · let t:=reflectIndex j
      have real:=coded_receiver M P full B zero t
      dsimp only at real
      rw [decode_source M P full B] at real
      have rr:=DiskCovering.N30.Lower.B16.Individual.WordSymmetry.reverse_receiver w total j
      have smallR : receiver r.word j.val<10:=by rw [word];omega
      let s : Fin 10:=⟨receiver r.word j.val,smallR⟩
      have sid : (reflectIndex s).cast hk.symm=shellAt M P (receiver w t.val) := by
        apply Fin.ext
        change 10-1-receiver r.word j.val=(receiver w t.val)%P.size
        rw [Nat.mod_eq_of_lt real.1,word,←rr.2,n]
      let G:=Classification.BoundaryFacePrices.face M.diagram (ix M P t.val)
      have step : ix M P (t+1).val=M.diagram.boundary.next (ix M P t.val) :=
        (periodic M hb P (t.val+1)).trans (advance M P t.val)
      refine ⟨G,three M (u:=boundarySite j) (v:=boundarySite (j+1)) (t:=shellSlot s) ?_ ?_ ?_⟩
      · rw [F.owner,(mirror_owner j).1,step];exact real.2.2.1
      · rw [F.owner,(mirror_owner j).2];exact real.2.1
      · rw [F.shell,sid];exact real.2.2.2
    · let t:=(reflectIndex (i+1)).cast hk.symm
      have next : finRotate P.size t=(reflectIndex i).cast hk.symm := by
        have cast (v : Fin 10) : finRotate P.size (v.cast hk.symm)=(finRotate 10 v).cast hk.symm := by
          apply Fin.ext
          simp only [finRotate_val,Fin.val_cast,hk]
        calc
          _ = (finRotate 10 (reflectIndex (i+1))).cast hk.symm := cast _
          _ = _ := congrArg (Fin.cast hk.symm) (by simpa only [finRotate_apply] using reflectIndex_rotate i)
      let p : Fin 16:=(prefixSum r.word (i.val+1):Fin 16)
      have ep : -p=(prefixSum w (t.val+1):Fin 16) := by
        simpa only [p,t,word,Fin.val_cast] using reflected_port w n total i
      have atSite:=coded_support M P full B t
      rw [decode_source M P full B] at atSite
      have id : F.labels (boundarySite p)=P.support t := by
        rw [F.owner,ep]
        exact (congrArg M.diagram.boundary.owner (periodic M hb P _)).trans atSite.symm
      refine ⟨P.outsideFace t,three M (u:=shellSlot i) (v:=shellSlot (i+1)) (t:=boundarySite p) ?_ ?_ ?_⟩
      · rw [F.shell,←next,P.outside_vertices];simp
      · rw [F.shell,P.outside_vertices];simp [t]
      · rw [id,P.outside_vertices];simp

/-- The source starts its positive shell walk at any of the ten true shell
sites. The central faces are pulled back under the very same frame as the
rebased word, including the four free deep labels. -/
theorem rotated_keys (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hk : P.size=10)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (a : Fin P.size) :
    let R:=Individual.CyclicPlacement.patch P a
    Nonempty (Frame M R hk) ∧ ∀ F : Frame M R hk,
      ((sourceWord M P full).rotate a.val,
        (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).image
          (fun G=>G.image F.labels.symm))∉sourceKeys := by
  let R:=Individual.CyclicPlacement.patch P a
  have bank:=bounded M R full hb hm.le (show Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram≤1 by omega)
  refine ⟨frame_exists M R hm hb hk,?_⟩
  intro F
  have observed:=physical_key_excluded M R full hb hk bank zero F
  simpa only [actualKey,R,Individual.CyclicPlacement.source_rotates M P full hm.le hb zero a] using observed

theorem rotated_backward_keys (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hk : P.size=10)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (a : Fin P.size) :
    let R:=Individual.CyclicPlacement.patch P a
    Nonempty (BackwardFrame M R hk) ∧ ∀ F : BackwardFrame M R hk,
      (((sourceWord M P full).rotate a.val).reverse,
        (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).image
          (fun G=>G.image F.labels.symm))∉sourceKeys := by
  let R:=Individual.CyclicPlacement.patch P a
  have bank:=bounded M R full hb hm.le (show Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram≤1 by omega)
  refine ⟨backward_frame M R hm hb hk,?_⟩
  intro F
  have observed:=backward_key_excluded M R full hb hk bank zero F
  simpa only [backwardKey,R,Individual.CyclicPlacement.source_rotates M P full hm.le hb zero a] using observed

/-- All twenty labelled shell readings of each central candidate use the
same original face set. Only the sixteen inner triangles must be looked up. -/
def AllReadings (hk : P.size=10) : Prop := ∀ a : Fin P.size,
  let R:=Individual.CyclicPlacement.patch P a
  let w:=(sourceWord M P full).rotate a.val
  let faces:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)
  (Nonempty (Frame M R hk) ∧ ∀ F : Frame M R hk,(w,faces.image (fun G=>G.image F.labels.symm))∉sourceKeys) ∧
  (Nonempty (BackwardFrame M R hk) ∧ ∀ F : BackwardFrame M R hk,
    (w.reverse,faces.image (fun G=>G.image F.labels.symm))∉sourceKeys)

theorem all_readings (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hk : P.size=10)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) : AllReadings M P full hk :=
  fun a=>⟨rotated_keys M P full hm hb hk zero a,rotated_backward_keys M P full hm hb hk zero a⟩

end PhysicalSource

end
end DiskCovering.N30.Lower.B17.Base16.B16.CandidateRows
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.Shell11
open DiskCovering.Geometry.Basic (length)

def rows := DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.unpackScaled payload

set_option maxRecDepth 100000 in
theorem checked : rows.length=497 ∧ rows.all check=true := by
  native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.Shell11
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.Shell12
open DiskCovering.Geometry.Basic (length)

def rows := DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.unpackScaled payload

set_option maxRecDepth 100000 in
theorem checked : rows.length=1554 ∧ rows.all check=true := by
  native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.Shell12
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch

def rows := unpackScaled payload

set_option maxRecDepth 100000 in
theorem accepted : rows.length=3514 ∧ rows.all checkedBudget=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Individual.ReflectedPlacement
open DiskCovering.N30.Lower.B16.Individual (Header Site checkRow digits entry entry_sound index_of_header jointEnergy originalHeaders owner prefixSum receiver shell site table table_size witness)
open DiskCovering.Geometry.Basic (cross length sqNorm)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement DiskCovering.N30.Lower.B16.Individual.PhysicalFloor Energy.Schur.SharedSchurKernel
open scoped BigOperators Fin.NatCast
noncomputable section

variable {k : ℕ}
def ix (pos : 0<k) (j : ℕ) : Fin k:=⟨j%k,Nat.mod_lt _ pos⟩

theorem here (pos : 0<k) (j : Fin k) : ix pos j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
private theorem step (pos : 0<k) (j : Fin k) : ix pos (j.val+1)=finRotate k j :=
  Fin.ext (finRotate_val j).symm

structure Families (k : ℕ) where
  pin : Fin 16→Point
  owner : Fin 16→Point
  shell : Fin k→Point
  carrier : Fin k→Point

def gather (k : ℕ) (z : Site→Point) : Families k :=
  ⟨fun j=>z (site j.val),fun j=>z (owner j.val),fun j=>z (shell k j.val),fun j=>z (witness k j.val)⟩

def mount (pos : 0<k) (F : Families k) (v : Site) : Point :=
  if h : v.val<16 then F.pin ⟨v.val,h⟩
  else if v.val<32 then F.owner ((v.val-16:ℕ):Fin 16)
  else if v.val<32+k then F.shell (ix pos (v.val-32))
  else F.carrier (ix pos (v.val-32-k))

theorem pin (pos : 0<k) (F : Families k) (j : Fin 16) :
    mount pos F (site j.val)=F.pin j := by
  have raw : (site j.val).val=j.val:=Nat.mod_eq_of_lt (by have :=j.isLt;omega)
  simp [mount,raw,j.isLt]

theorem own (pos : 0<k) (F : Families k) (j : ℕ) :
    mount pos F (owner j)=F.owner (j:Fin 16) := by
  have small : j%16<16:=Nat.mod_lt _ (by decide)
  have raw : (owner j).val=16+j%16:=Nat.mod_eq_of_lt (by omega)
  have a : ((j%16:ℕ):Fin 16)=(j:Fin 16):=Fin.ext (Nat.mod_mod _ _)
  simp only [mount,raw,dite_eq_right (show ¬16+j%16<16 by omega),ite_eq_left (show 16+j%16<32 by omega),
    Nat.add_sub_cancel_left,a]

private theorem shell_at (pos : 0<k) (small : k≤12) (F : Families k) (j : ℕ) :
    mount pos F (shell k j)=F.shell (ix pos j) := by
  have sm:=Nat.mod_lt j pos
  have raw : (shell k j).val=32+j%k:=Nat.mod_eq_of_lt (by omega)
  have a : ix pos (j%k)=ix pos j:=Fin.ext (Nat.mod_mod _ _)
  simp only [mount,raw,dite_eq_right (show ¬32+j%k<16 by omega),ite_eq_right (show ¬32+j%k<32 by omega),
    ite_eq_left (show 32+j%k<32+k by omega),Nat.add_sub_cancel_left,a]

private theorem carrier_at (pos : 0<k) (small : k≤12) (F : Families k) (j : Fin k) :
    mount pos F (witness k j.val)=F.carrier j := by
  have sm:=j.isLt
  have raw : (witness k j.val).val=32+k+j.val:=Nat.mod_eq_of_lt (by omega)
  have sub : 32+k+j.val-32-k=j.val:=by omega
  simp only [mount,raw,dite_eq_right (show ¬32+k+j.val<16 by omega),ite_eq_right (show ¬32+k+j.val<32 by omega),
    ite_eq_right (show ¬32+k+j.val<32+k by omega),sub,here]

private theorem gather_own (z : Site→Point) (j : ℕ) :
    (gather k z).owner (j:Fin 16)=z (owner j) := by
  change z (owner (j%16))=_
  simp [owner]

private theorem gather_shell (pos : 0<k) (z : Site→Point) (j : ℕ) :
    (gather k z).shell (ix pos j)=z (shell k j) := by simp [gather,ix,shell]

private structure Rods (pos : 0<k) (F : Families k) (s : ℝ) (w : List ℕ) : Prop where
  tight : ∀ j,sqDist (F.pin j) (F.owner j)=s^2 ∧ sqDist (F.pin j) (F.owner (j+1))=s^2
  face : ∀ i,sqDist (F.carrier i) (F.shell i)≤s^2 ∧ sqDist (F.carrier i) (F.shell (finRotate k i))≤s^2 ∧
    sqDist (F.carrier i) (F.owner (prefixSum w (i.val+1):Fin 16))≤s^2
  inward : ∀ j,sqNorm (fourPoint (F.shell (ix pos (receiver w j.val))) (F.pin j)
    (F.owner j) (F.owner (j+1)))≤s^2

private theorem next_owner (j : Fin 16) : ((j.val+1:ℕ):Fin 16)=j+1 := by simp

private theorem from_contacts {z : Site→Point} {s : ℝ} {code : ℕ} (pos : 0<k)
    (H : Contacts z s k code) : Rods pos (gather k z) s (digits k code) := by
  constructor
  · intro j
    rw [←next_owner j,gather_own]
    exact H.tight j
  · intro i
    have h:=H.face i
    rw [←step pos i,gather_shell,gather_own]
    exact h
  · intro j
    rw [←next_owner j,gather_own,gather_shell]
    exact H.inward j

private theorem to_contacts {s : ℝ} (pos : 0<k) (small : k≤12) (F : Families k) (code : ℕ)
    (H : Rods pos F s (digits k code)) : Contacts (mount pos F) s k code := by
  constructor
  · intro j
    simp only [pin,own,Fin.cast_val_eq_self,next_owner]
    exact H.tight j
  · intro i
    simp only [carrier_at pos small,shell_at pos small,own,here,step]
    exact H.face i
  · intro j
    simp only [pin,shell_at pos small,own,Fin.cast_val_eq_self,next_owner]
    exact H.inward j

def reverse (F : Families k) : Families k :=
  ⟨fun j=>reflectPoint (F.pin (reflectIndex j)),fun j=>reflectPoint (F.owner (-j)),
    fun i=>reflectPoint (F.shell (reflectIndex i)),
    fun i=>reflectPoint (F.carrier (reflectIndex (finRotate k i)))⟩

private theorem keep (p q : Point) : sqDist (reflectPoint p) (reflectPoint q)=sqDist p q := by
  dsimp [reflectPoint,sqDist];ring

private theorem keep_four (p q a b : Point) :
    sqNorm (fourPoint (reflectPoint p) (reflectPoint q) (reflectPoint a) (reflectPoint b))=
      sqNorm (fourPoint p q b a) := by dsimp [reflectPoint,sqNorm,fourPoint];ring

private theorem endpoints (j : Fin 16) : -j=reflectIndex j+1 ∧ -(j+1)=reflectIndex j := by
  revert j
  decide +kernel

private theorem reflected_rods {w : List ℕ} (len : w.length=k) (total : w.sum=16) (pos : 0<k)
    {s : ℝ} (F : Families k) (H : Rods pos F s w) : Rods pos (reverse F) s w.reverse := by
  subst k
  constructor
  · intro j
    simp only [reverse,keep,(endpoints j).1,(endpoints j).2]
    exact ⟨(H.tight (reflectIndex j)).2,(H.tight (reflectIndex j)).1⟩
  · intro i
    let t:=reflectIndex (finRotate w.length i)
    have h:=H.face t
    have hsup : -(prefixSum w.reverse (i.val+1):Fin 16)=
        (prefixSum w ((reflectIndex (finRotate w.length i)).val+1):Fin 16) :=
      DiskCovering.N30.Lower.B16.Individual.WordSymmetry.reverse_support w total i
    simp only [reverse,keep,hsup]
    rw [show reflectIndex i=finRotate w.length t from (reflectIndex_rotate i).symm]
    exact ⟨h.2.1,h.1,h.2.2⟩
  · intro j
    have rr:=DiskCovering.N30.Lower.B16.Individual.WordSymmetry.reverse_receiver w total j
    have e : reflectIndex (ix pos (receiver w.reverse j.val))=ix pos (receiver w (reflectIndex j).val) := by
      apply Fin.ext
      change w.length-1-receiver w.reverse j.val%w.length=receiver w (reflectIndex j).val%w.length
      rw [Nat.mod_eq_of_lt rr.1,←rr.2,Nat.mod_eq_of_lt (by omega)]
    simp only [reverse,keep_four,(endpoints j).1,(endpoints j).2,e]
    exact H.inward (reflectIndex j)

def cycle {n : ℕ} (v : Fin n→Point) := ∑ i,cross (v i) (v (finRotate n i))

private theorem reflected_cycle {n : ℕ} (v : Fin n→Point) (f : Fin n ≃ Fin n)
    (orientation : ∀ i,finRotate n (f (finRotate n i))=f i) :
    cycle (fun i=>reflectPoint (v (f i)))=cycle v := by
  let e:=(finRotate n).trans f
  change (∑ i,cross _ _)=_
  calc
    _=∑ i,cross (v (e i)) (v (finRotate n (e i))) := by
      apply Finset.sum_congr rfl
      intro i _
      change cross (reflectPoint (v (f i))) (reflectPoint (v (f (finRotate n i))))=
        cross (v (f (finRotate n i))) (v (finRotate n (f (finRotate n i))))
      rw [orientation]
      dsimp [reflectPoint,cross];ring
    _=_:=Equiv.sum_comp e (fun i=>cross (v i) (v (finRotate n i)))

private theorem own_flux (pos : 0<k) (F : Families k) : cycleFlux 16 owner (mount pos F)=cycle F.owner := by
  unfold cycleFlux cycle
  apply Finset.sum_congr rfl
  intro i _
  simp only [own,Fin.cast_val_eq_self]
  exact congrArg (cross (F.owner i)) (congrArg F.owner (Fin.ext (by
    simp only [Fin.val_natCast,finRotate_val,Nat.mod_mod])))

private theorem shell_flux (pos : 0<k) (small : k≤12) (F : Families k) :
    cycleFlux k (shell k) (mount pos F)=cycle F.shell := by
  unfold cycleFlux cycle
  apply Finset.sum_congr rfl
  intro i _
  simp only [shell_at pos small,here]
  exact congrArg (cross (F.shell i)) (congrArg F.shell (Fin.ext (by simp only [ix,finRotate_val,Nat.mod_mod])))

private theorem reflect_fluxes (pos : 0<k) (small : k≤12) (z : Site→Point) :
    let y:=mount pos (reverse (gather k z))
    cycleFlux 16 owner y=cycleFlux 16 owner z ∧ cycleFlux k (shell k) y=cycleFlux k (shell k) z := by
  constructor
  · rw [own_flux]
    let e : Fin 16 ≃ Fin 16:=Equiv.neg _
    have commute (j : Fin 16) : finRotate 16 (e (finRotate 16 j))=e j := by
      change finRotate 16 (-(finRotate 16 j)) = -j
      simp only [finRotate_apply];abel
    have h:=reflected_cycle (gather k z).owner e commute
    refine h.trans ?_
    unfold cycle cycleFlux
    simp only [gather,finRotate_val]
  · rw [shell_flux pos small]
    let e : Equiv.Perm (Fin k):=reflectIndex_involutive.toPerm reflectIndex
    have h:=reflected_cycle (gather k z).shell e reflectIndex_rotate
    refine h.trans ?_
    unfold cycle cycleFlux
    simp only [gather,finRotate_val]

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "r₀" => optimalRadius M.count

/-- Original limiting measurements in the opposite ring orientation. Every
shell coordinate uses the same reflection as the pins and the face witnesses. -/
theorem measured_reverse {c target : ℕ} (R : Rim (original M).val k c) (upper : k≤12)
    (total : (digits k target).sum=16) (word : digits k target=(digits k c).reverse)
    {u : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M u) (A : Anchors M u) (empty : originalRuns M u=∅) :
    ∃ y : Site→Point, Contacts y r₀ k target ∧
      (∀ i : Fin 16, sqNorm (y (site i.val))=1) ∧
      jointEnergy y=jointEnergy (DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.points M R) ∧
      cycleFlux 16 owner y=cycleFlux 16 owner (DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.points M R) ∧
      cycleFlux k (shell k) y=cycleFlux k (shell k) (DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.points M R) ∧
      ∀ i : ℕ, i<k → y (shell k i) =
        reflectPoint (DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.points M R (shell k (k-1-i))) := by
  have lower : 0<k := by have := R.P.size_ge_three; have := R.size; omega
  let z:=DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.points M R
  let n:=k
  let w:=digits n c
  have pos : 0<n:=by dsimp [n];omega
  have sum : w.sum=16 := by simpa only [word,List.sum_reverse] using total
  let F:=reverse (gather n z)
  let y:=mount pos F
  have raw:=from_contacts pos (DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.contacts M R S A empty upper)
  have mirrors:=reflected_rods (show w.length=n by simp [w,digits]) sum pos (gather n z) raw
  have rods : Contacts y r₀ n target := to_contacts pos upper F _ (word.symm ▸ mirrors)
  have costs:=reflect_fluxes pos upper z
  have unit (j : Fin 16) : sqNorm (y (site j.val))=1 := by
    rw [show y (site j.val)=reflectPoint (z (site (reflectIndex j).val)) from pin pos F j]
    have norm (p : Point) : sqNorm (reflectPoint p)=sqNorm p := by dsimp [sqNorm,reflectPoint];ring
    dsimp only [z]
    rw [norm,DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.pin,B15.PositiveCells.pin_unit]
  have same : jointEnergy y=jointEnergy z := by
    apply joint_of_mounted (15:Fin 16) true
    intro j
    have e : (15:Fin 16)-j=reflectIndex j := by revert j;decide +kernel
    have hp : y (site j.val)=reflectPoint (z (site (reflectIndex j).val)) := pin pos F j
    simpa only [movedPin,ite_true,e] using hp
  refine ⟨y,rods,unit,same,costs.1,costs.2,?_⟩
  intro i hi
  rw [show y (shell k i) = F.shell (ix pos i) from shell_at pos upper F i]
  change reflectPoint (z (shell k (reflectIndex (ix pos i)).val)) = _
  rw [show (reflectIndex (ix pos i)).val = k-1-i by dsimp only [reflectIndex,ix,n];rw [Nat.mod_eq_of_lt hi]]

/-- A checked canonical row can be used in the opposite cyclic orientation.
The same reflection acts on the switches, owners, shell sites and witnesses. -/
theorem reversed_row (i : Fin 6513) {c : ℕ} (R : Rim (original M).val (entry i).k c)
    (word : digits (entry i).k (entry i).code=(digits (entry i).k c).reverse)
    {u : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M u) (A : Anchors M u) (empty : originalRuns M u=∅)
    (debit : Debit M R (entry i).debit) : False := by
  let z:=DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.points M R
  let n:=(entry i).k
  let w:=digits n c
  have ck:=table.property (i.cast table_size.symm)
  change checkRow (entry i)=true at ck
  obtain ⟨lower,upper,_,total,_⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp ck).1
  have pos : 0<n:=by dsimp [n];omega
  have sum : w.sum=16 := by simpa only [word,List.sum_reverse] using total
  let F:=reverse (gather n z)
  let y:=mount pos F
  have raw:=from_contacts pos (DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.contacts M R S A empty upper)
  have mirrors:=reflected_rods (show w.length=n by simp [w,digits]) sum pos (gather n z) raw
  have rods : Contacts y r₀ n (entry i).code := to_contacts pos upper F _ (word.symm ▸ mirrors)
  have costs:=reflect_fluxes pos upper z
  have unit (j : Fin 16) : sqNorm (y (site j.val))=1 := by
    rw [show y (site j.val)=reflectPoint (z (site (reflectIndex j).val)) from pin pos F j]
    have norm (p : Point) : sqNorm (reflectPoint p)=sqNorm p := by dsimp [sqNorm,reflectPoint];ring
    dsimp only [z]
    rw [norm,DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.pin,B15.PositiveCells.pin_unit]
  have same : jointEnergy y=jointEnergy z := by
    apply joint_of_mounted (15:Fin 16) true
    intro j
    have e : (15:Fin 16)-j=reflectIndex j := by revert j;decide +kernel
    have hp : y (site j.val)=reflectPoint (z (site (reflectIndex j).val)) := pin pos F j
    simpa only [movedPin,ite_true,e] using hp
  have rpos : 0≤r₀ := by linarith only [M.above_fifth]
  apply (entry_sound i).excludes y
  · exact shape_bound _ ck y r₀ (pow_le_pow_left₀ rpos (radius_bound M).le 2) rods
      (costs.1.trans_le (DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.outer M R))
      (costs.2.trans_le (DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.core M R upper debit))
  · exact (unit_anchor _ ck y unit).le
  · rw [same];exact DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement.joint M R

theorem physical_reverse (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root))
    (full : originalBlock M.root=interiorSites M.diagram.center)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0)
    {u : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M u) (A : Anchors M u) (empty : originalRuns M u=∅)
    {d : ℕ} (available : PhysicalCredit M d) :
    (P.size,Nat.ofDigits 4 (sourceWord M P full),d)∉originalHeaders := by
  let w:=sourceWord M P full
  let B:=bounded M P full hb hn (show Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram≤1 by omega)
  have length : w.length=P.size := by simp [w,sourceWord]
  have small (x : ℕ) (hx : x∈w.reverse) : x<4 := by
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp (List.mem_reverse.mp hx)
    have h:=B.cap (B15.PositiveCells.ShellFan.shellAt M P j)
    omega
  have reflected : digits P.size (Nat.ofDigits 4 w)=w.reverse := by
    simpa only [List.length_reverse,List.reverse_reverse,length] using decode_word w.reverse small
  intro hit
  obtain ⟨i,head⟩:=index_of_header hit
  have size : (entry i).k=P.size:=congrArg Prod.fst head
  have code : (entry i).code=Nat.ofDigits 4 w:=congrArg (fun h : Header=>h.2.1) head
  have debit : (entry i).debit=d:=congrArg (fun h : Header=>h.2.2) head
  let c:=sourceCode M P full
  have record : Nonempty (Rim (original M).val (entry i).k c) := by rw [size];exact source M hn hb P full B zero
  let R:=record.some
  apply reversed_row M i R _ S A empty (debit.symm ▸ debit_of_credit M R available)
  rw [size,code,reflected,show digits P.size c=w from decode_source M P full B]

/-- The full row is checked only on its representative. Every physical rotation
and reversal uses the original site incidences and an ordinary kernel proof. -/
theorem physical_dihedral (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root))
    (full : originalBlock M.root=interiorSites M.diagram.center)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (a : Fin P.size) (mirror : Bool)
    {u : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M u) (A : Anchors M u) (empty : originalRuns M u=∅)
    {d : ℕ} (available : PhysicalCredit M d) :
    let w:=(sourceWord M P full).rotate a.val
    (P.size,Nat.ofDigits 4 (if mirror then w else w.reverse),d)∉originalHeaders := by
  cases mirror
  · exact DiskCovering.N30.Lower.B17.Base16.B16.Individual.CyclicPlacement.physical_rotations M P full hn hb zero a S A empty available
  · have h:=physical_reverse M hn hb (DiskCovering.N30.Lower.B17.Base16.B16.Individual.CyclicPlacement.patch P a) full zero S A empty available
    change (P.size,Nat.ofDigits 4 (sourceWord M (DiskCovering.N30.Lower.B17.Base16.B16.Individual.CyclicPlacement.patch P a) full),d)∉originalHeaders at h
    simpa only [DiskCovering.N30.Lower.B17.Base16.B16.Individual.CyclicPlacement.source_rotates M P full hn hb zero a,ite_true] using h

end
end DiskCovering.N30.Lower.B17.Base16.B16.Individual.ReflectedPlacement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price
open scoped Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
structure RimMap (z : Site→Point) (rev : Bool) (shift width : ℕ) (i : Fin (original M).val.B) : Prop where
  pins : ∀ j≤width,z (pin (shift+j))=reflect rev (originalPin M (afterPin M i (if rev then width-j else j)))
  owners : ∀ j<width,z (own (shift+j))=reflect rev (originalCenter M (namedOwner M i width rev j))

theorem whole_rims (hb : (original M).val.B=16) {i t : Fin (original M).val.B} {d : Description}
    (R : PinReading M hb i t d) (y : Site→Point) :
    let z:=circleChart M hb (origin M hb i d) d.reversed y
    RimMap M z d.reversed 0 d.width i ∧ RimMap M z d.reversed d.chart.2 4 t := by
  let z:=circleChart M hb (origin M hb i d) d.reversed y
  have slot (k : ℕ) : pin k=pin ((k:Fin 16)).val:=by change node (k%16)=node ((k%16)%16);rw [Nat.mod_mod]
  have pins (k : ℕ) : z (pin k)=reflect d.reversed (originalPin M
      (idx M hb (origin M hb i d) d.reversed (k:Fin 16))):=by
    rw [slot k];exact on_pin M hb _ _ y _
  dsimp only [z] at pins
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro j hj;simp only [zero_add,pins,R.start j hj]
  · intro j hj;simpa only [zero_add] using first_owner M hb R y hj
  · intro j hj;rw [pins,R.nextCap j hj]
  · intro j hj;exact second_owner M hb R y hj

variable {w : Leg (original M).val→ℝ}
theorem path_of_slots (C : MinimumCell M w) (rev : Bool) (z : Site→Point) (cap : Cap)
    {n : ℕ} (size : n=2*C.pairs) (width : cap.chain.length=n+1)
    (named : ∀ k : Fin (n+1),z (node (cap.chain.get (k.cast width.symm)))=
      reflect rev (world M (C.points ((if rev then k.rev else k).cast (congrArg (·+1) size))))) :
    PathMap M C rev z cap := by
  have len:=width.trans (congrArg (·+1) size)
  refine ⟨len,?_⟩
  intro j u hu
  let k:=j.cast (congrArg (·+1) size.symm)
  have pos : cap.chain.get (k.cast width.symm)=u:=(List.getElem?_eq_some_iff.mp hu).choose_spec
  have idx : k.cast (congrArg (·+1) size)=j:=Fin.ext rfl
  rw [←pos,named,readPath]
  cases rev
  · rfl
  · simp only [eq_self,ite_true,Fin.cast_rev,idx]

private theorem cast_last {n m : ℕ} (h : n=m) :
    (Fin.last n).cast (congrArg (·+1) h)=Fin.last m:=Fin.ext h

/-- Indexed original vertices at the two ends of a four- or six-rod
interval, including the correct facing owners under reversal. -/
theorem boundary_slots (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w)
    {n : ℕ} (size : n=2*C.pairs) (lo : 0<n) (z : Site→Point) (rev : Bool)
    {s b : ℕ} (len : b=C.inside+2) (R : RimMap M z rev s b C.first) (room : s+b≤16) :
    let q:=fun j : Fin (n+1)=>reflect rev (world M (C.points ((if rev then j.rev else j).cast (congrArg (·+1) size))))
    z (node s)=q 0 ∧ z (node (16+s))=q ⟨1,by omega⟩ ∧
    z (node (16+s+(b-1)))=q ⟨n-1,by omega⟩ ∧ z (node ((s+b)%16))=q (Fin.last n) := by
  let i:=C.first
  let t:=afterPin M i (C.inside+2)
  let e : Fin (2*C.pairs):=⟨0,by omega⟩
  let f : Fin (2*C.pairs):=⟨n-1,by omega⟩
  have front:=facing_sites M hb S C
  have qa : world M (C.points 0)=originalPin M i:=by rw [C.ends.1,world_pin]
  have qb : world M (C.points (Fin.last (2*C.pairs)))=originalPin M t:=by rw [C.ends.2,world_pin]
  have left : world M (C.points e.succ)=originalCenter M (leftOwner M C):=by rw [front.first e rfl,world_site];rfl
  have right : world M (C.points f.castSucc)=originalCenter M (rightOwner M C):=by
    rw [front.last f (by change n-1+1=2*C.pairs;omega),world_site];rfl
  have next : afterPin M i 1=(original M).val.boundary.next i:=after_step M i 0
  have bpos : 0<b:=by omega
  have ids : node s=pin (s+0) ∧ node (16+s)=own (s+0) ∧ node (16+s+(b-1))=own (s+(b-1)):=by
    simp only [pin,own,Nat.add_zero,Nat.mod_eq_of_lt (by omega : s<16),
      Nat.mod_eq_of_lt (by omega : s+(b-1)<16),Nat.add_assoc,and_self]
  have endId : node ((s+b)%16)=pin (s+b):=rfl
  have p0:=R.pins 0 (by omega)
  have pN:=R.pins b le_rfl
  have c0:=R.owners 0 bpos
  have cN:=R.owners (b-1) (by omega)
  have leftID : (original M).val.boundary.owner (afterPin M i 1)=leftOwner M C:=congrArg _ next
  have rightID : (original M).val.boundary.owner (afterPin M i b)=rightOwner M C:=by rw [len];rfl
  let X (k : Fin (n+1)) := k.cast (congrArg (·+1) size)
  have x0 : X 0=0:=rfl
  have xn : X (Fin.last n)=Fin.last (2*C.pairs):=cast_last size
  have x1 : X ⟨1,by omega⟩=e.succ:=Fin.ext rfl
  have xL : X ⟨n-1,by omega⟩=f.castSucc:=Fin.ext rfl
  have flip0 : (0:Fin (n+1)).rev=Fin.last n:=Fin.ext (by rw [Fin.val_rev];simp)
  have flipN : (Fin.last n).rev=0:=Fin.ext (by rw [Fin.val_rev];simp)
  have flip1 : (⟨1,by omega⟩:Fin (n+1)).rev=⟨n-1,by omega⟩:=Fin.ext (by rw [Fin.val_rev];simp)
  have flipL : (⟨n-1,by omega⟩:Fin (n+1)).rev=⟨1,by omega⟩:=Fin.ext (by rw [Fin.val_rev];dsimp only;omega)
  have sub : b-1+1=b:=by omega
  have back : b-1-(b-1)+1=1:=by omega
  have zero : afterPin M C.first 0=C.first:=rfl
  have qlast : world M (C.points (Fin.last (2*C.pairs)))=originalPin M (afterPin M C.first b):=by
    rw [len];exact qb
  have aa : world M (C.points e.succ)=originalCenter M ((original M).val.boundary.owner (afterPin M C.first 1)):=
    left.trans (congrArg (originalCenter M) leftID.symm)
  have bb : world M (C.points f.castSucc)=originalCenter M ((original M).val.boundary.owner (afterPin M C.first b)):=
    right.trans (congrArg (originalCenter M) rightID.symm)
  let q (j : Fin (n+1)):=reflect rev (world M (C.points (X (if rev then j.rev else j))))
  change z (node s)=q 0 ∧ z (node (16+s))=q ⟨1,_⟩ ∧
    z (node (16+s+(b-1)))=q ⟨n-1,_⟩ ∧ z (node ((s+b)%16))=q (Fin.last n)
  rw [ids.1,ids.2.1,ids.2.2,endId,p0,c0,cN,pN]
  cases rev <;>
    simp only [q,Bool.false_eq_true,ite_false,ite_true,namedOwner,Nat.sub_zero,Nat.sub_self,sub,
      flip0,flipN,flip1,flipL,x0,xn,x1,xL,qa,qlast,aa,bb,zero,i,Nat.zero_add,true_and,eq_self]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell physical)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

structure Chunk where
  slots : List (B15.PositiveCells.OriginalRows.N M)
  caps : List (original M).val.Face

def fourChunk {C : MinimumCell M w} {j : Fin (2*C.pairs+1)} {e f : (original M).val.Face}
    {F : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar.Realization M C j e f} {rev : Bool} (K : FourPacket M F rev) : Chunk M :=
  ⟨[.face f,.site K.kernel.extra],[e]⟩

def sixChunk {C : MinimumCell M w} {six : C.band=.six}
    {P : Bridge (original M).val ((original M).val.boundary.next C.first)
      (path (original M).val ((original M).val.boundary.next C.first) 3)}
    {f g : (original M).val.Face} {S : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.PairedTen.Six M C six P f g} {ear rev : Bool} (K : SixPacket M S ear rev) : Chunk M :=
  ⟨[.site P.middle,.face K.left.face,.face K.right.face,.site K.left.extra,.site K.right.extra],
    [K.faces 0,K.faces 1,K.faces 2]⟩

/-- The two cap metadata blocks precede all original cap circumcenters in
the same global chart. The caller provides only genuine original face and
site names; the source point coordinates are read from the minimum. -/
def book (A B : Chunk M) : List (B15.PositiveCells.OriginalRows.N M) :=
  A.slots++B.slots++(A.caps++B.caps).map B15.PositiveCells.OriginalRows.Name.face

def interior (A B : Chunk M) (v : Site) : Point :=
  ((book M A B)[v.val-32]?).elim (0,0) (B15.PositiveCells.OriginalRows.position M)

theorem in_book (A B : Chunk M) (hb : (original M).val.B=16) (a : Fin 16) (rev : Bool) {k : ℕ}
    (small : 32+k<96) {X : B15.PositiveCells.OriginalRows.N M} (look : (book M A B)[k]?=some X) :
    circleChart M hb a rev (interior M A B) (node (32+k))=reflect rev (B15.PositiveCells.OriginalRows.position M X) := by
  have val : (node (32+k)).val=32+k:=Nat.mod_eq_of_lt small
  unfold circleChart
  rw [dite_eq_right (by rw [val];omega),dite_eq_right (by rw [val];omega)]
  unfold interior
  rw [val,show 32+k-32=k by omega,look]; rfl

theorem read_first (A B : Chunk M) {k : ℕ} {X : B15.PositiveCells.OriginalRows.N M} (h : A.slots[k]?=some X) :
    (book M A B)[k]?=some X := by
  obtain ⟨lt,_⟩:=List.getElem?_eq_some_iff.mp h
  rw [book,List.getElem?_append_left (by rw [List.length_append];omega),List.getElem?_append_left lt,h]

theorem read_second (A B : Chunk M) {k : ℕ} {X : B15.PositiveCells.OriginalRows.N M} (h : B.slots[k]?=some X) :
    (book M A B)[A.slots.length+k]?=some X := by
  obtain ⟨lt,_⟩:=List.getElem?_eq_some_iff.mp h
  rw [book,List.getElem?_append_left (by rw [List.length_append];omega),List.getElem?_append_right (by omega),
    show A.slots.length+k-A.slots.length=k by omega,h]

theorem read_face (A B : Chunk M) {k : ℕ} {f : (original M).val.Face} (h : (A.caps++B.caps)[k]?=some f) :
    (book M A B)[A.slots.length+B.slots.length+k]?=some (.face f) := by
  rw [book,List.getElem?_append_right (by rw [List.length_append];omega),List.length_append,
    show A.slots.length+B.slots.length+k-(A.slots.length+B.slots.length)=k by omega,List.getElem?_map,h]; rfl

def PlacedPair (w : Leg (original M).val→ℝ) : Prop :=
  (∀ (C : MinimumCell M w) (j : Fin (2*C.pairs+1)) (e f : (original M).val.Face)
    (F : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar.Realization M C j e f) (rev : Bool),Nonempty (FourPacket M F rev)) ∧
  ∀ (C : MinimumCell M w) (h : C.band=.six) (P : Bridge (original M).val ((original M).val.boundary.next C.first)
    (path (original M).val ((original M).val.boundary.next C.first) 3)) (f g : (original M).val.Face)
    (S : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.PairedTen.Six M C h P f g),C.inside=2 → ∀ ear rev : Bool,
      DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val P (reading ear rev) → Nonempty (SixPacket M S ear rev)

theorem supplied (hb : M.diagram.B=16) : ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ PlacedPair M w := by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  have size : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  exact ⟨w,S,fun _ _ _ _ F=>four_packet M size F,fun _ _ _ _ _ S two=>six_packet M size S two⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Lower.B16.LongCells.Eight (left)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Energy.Graph.IntegerGram
open Classification.ShortSeparator (path)
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable (C : MinimumCell M w) (eight : C.band=.eight) (K : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.Original M C eight)
variable (hb : (original M).val.B=16)

theorem cap_area (s : ℕ) (size : C.inside=s) (width : s=3 ∨ s=4) :
    valuation (z M C eight K hb) ((outerFan s).flatMap triangle)=
      8*∑ f∈Classification.ThreeEdge.capFaces (original M).val (rawCut M C eight K),B15.PositiveCells.OriginalRows.originalArea M f:=by
  let D:=(original M).val
  let G:=rawCut M C eight K
  let i:=D.boundary.next C.first
  let o:=O M C
  let v:=z M C eight K hb
  let c:=originalCenter M
  let fee (e : Fin D.m×Fin D.m):=cross (c e.1) (c e.2)
  have place (j : ℕ) : D.boundary.owner (path D i j)=o j:=by
    apply congrArg D.boundary.owner
    change ((finRotate D.B)^[j]) (D.boundary.next C.first)=((finRotate D.B)^[j+1]) C.first
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary]
    exact (Function.iterate_add_apply (finRotate D.B) j 1 C.first).symm
  have hi : C.inside+1<D.B:=by have hB : D.B=16:=hb;omega
  have trace:=Classification.ThreeEdge.cap_integral D (Nat.zero_lt_succ _) hi G fee (fun a b=>by dsimp [fee,cross];ring)
  have localFee (f : D.Face) : (∑ e∈directedEdges (positiveTriangle f),fee e)=2*B15.PositiveCells.OriginalRows.originalArea M f:=
    B15.PositiveCells.OriginalRows.face_flux M f
  simp only [localFee,←Finset.mul_sum] at trace
  rw [Classification.ShortCaps.steps,Finset.sum_image (Classification.ShortCaps.path_injOn D i hi.le)] at trace
  have charge (j : ℕ) : fee (Classification.ShortCaps.outerPair D (path D i j))=cross (c (o j)) (c (o (j+1))):=by
    change cross (c (D.boundary.owner (path D i j))) (c (D.boundary.owner (D.boundary.next (path D i j))))=_
    rw [←Classification.ShortCaps.path_step,place,place]
  simp only [charge] at trace
  let capAmount:=∑ f∈Classification.ThreeEdge.capFaces D G,B15.PositiveCells.OriginalRows.originalArea M f
  change 2*capAmount=
    (∑ j∈Finset.range (C.inside+1),cross (c (o j)) (c (o (j+1))))-
    cross (c (D.boundary.owner i)) (c (K.site 1))-cross (c (K.site 1)) (c (K.site 2))-
    cross (c (K.site 2)) (c (D.boundary.owner (path D i (C.inside+1)))) at trace
  have first : D.boundary.owner i=o 0:=place 0
  rw [first,place] at trace
  have atOwner (j : Fin 6) : v (node (16+j.val))=c (o j.val):=by
    have j16 : j.val<16:=j.isLt.trans_le (by decide : 6≤16)
    rw [show node (16+j.val)=own j.val by simp [own,Nat.mod_eq_of_lt j16]]
    exact owner_position M C eight K hb (j.castLE (by decide : 6≤16))
  have o0 : v (node 16)=c (o 0):=atOwner 0
  have o1 : v (node 17)=c (o 1):=atOwner 1
  have o2 : v (node 18)=c (o 2):=atOwner 2
  have o3 : v (node 19)=c (o 3):=atOwner 3
  have o4 : v (node 20)=c (o 4):=atOwner 4
  have o5 : v (node 21)=c (o 5):=atOwner 5
  have x : v (node 32)=c (K.site 1):=rfl
  have y : v (node 33)=c (K.site 2):=rfl
  change valuation v ((outerFan s).flatMap triangle)=8*capAmount
  rcases width with rfl|rfl
  · change valuation v ([(16,17,18),(16,18,19),(16,19,20),(16,20,33),(16,33,32)].flatMap triangle)=_
    rw [size] at trace
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd] at trace
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,value_append,triangle_value]
    rw [o0,o1,o2,o3,o4,x,y]
    dsimp only [orient,cross,vsub,Prod.fst,Prod.snd] at trace ⊢
    linarith only [trace]
  · change valuation v ([(16,17,18),(16,18,19),(16,19,20),(16,20,21),(16,21,33),(16,33,32)].flatMap triangle)=_
    rw [size] at trace
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd] at trace
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,value_append,triangle_value]
    rw [o0,o1,o2,o3,o4,o5,x,y]
    dsimp only [orient,cross,vsub,Prod.fst,Prod.snd] at trace ⊢
    linarith only [trace]

theorem residual_bill (s faces : ℕ) (size : C.inside=s) (width : s=3 ∨ s=4) (hn : M.diagram.m=30) (T : Sides M C eight K)
    (enough : 39≤(Classification.ThreeEdge.capFaces (original M).val (rawCut M C eight K)).card+faces) :
    Fits (z M C eight K hb) (optimalRadius M.count) (residualCharge s faces):=by
  let D:=(original M).val
  let G:=rawCut M C eight K
  let A:=Classification.ThreeEdge.capFaces D G
  let B:=Finset.univ.image K.face
  let v:=z M C eight K hb
  let r:=optimalRadius M.count
  let b:=C.first.cast hb
  have inj:=K.face_injective
  have dis : Disjoint A B:=by
    apply Finset.disjoint_left.mpr
    intro f hf hB
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hB
    exact T.outside j hf
  have cardB : B.card=3:=by simp only [B,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have auc:=(diagram_faces D).2
  have count : D.m=30:=by dsimp [D];rw [M.trace_initial];exact hn
  have total : Fintype.card D.Face=42:=by rw [Fintype.card_coe];have hB : D.B=16:=hb;change D.faces.card=42;omega
  have left : (Finset.univ\(A∪B)).card≤faces:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,total,Finset.card_union_of_disjoint dis,cardB]
    change 39≤A.card+faces at enough
    omega
  have sub:=residual_price M hb b false (spill M C eight K) (A∪B)
  have cost:=cap_area M C eight K hb s size width
  have kernel : valuation v (((chainRoots s).map Prod.snd).flatMap triangle)=8*∑ f∈B,B15.PositiveCells.OriginalRows.originalArea M f:=by
    rw [Finset.sum_image inj.injOn]
    change valuation v (((chainRoots s).map Prod.snd).flatMap triangle)=8*∑ j : Fin 3,B15.PositiveCells.OriginalRows.originalArea M (K.face j)
    rw [roots_eq,sum_value]
    dsimp only [v]
    simp only [List.map_ofFn,Function.comp_apply,root_cost M C eight K hb s size (by omega),List.sum_ofFn,←Finset.mul_sum]
  rw [Finset.sum_union dis] at sub
  have upper:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 8*((Finset.univ\(A∪B)).card:ℝ)≤8*(faces:ℝ) by exact_mod_cast (Nat.mul_le_mul_left 8 left))
      (by norm_num [triCap] : (0:ℝ)≤triCap)) (sq_nonneg r)
  dsimp only [Fits,residualCharge,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost]
  rw [ite_eq_right Bool.false_ne_true]
  change valuation v (cycle own++neg ((outerFan s++(chainRoots s).map Prod.snd).flatMap triangle))≤
    8*(((0:ℚ):ℝ)+r^2*(((faces:ℚ)*triCap:ℚ):ℝ))
  rw [List.flatMap_append]
  unfold valuation at sub cost kernel ⊢
  rw [value_append,neg,value_scale,value_append,kernel]
  dsimp only [v,A] at cost ⊢
  rw [cost]
  push_cast
  norm_num
  dsimp only [v,A,D,G,b,r] at sub upper ⊢
  unfold z
  linarith only [sub,upper]

theorem bill (s : ℕ) (size : C.inside=s) (width : s=3 ∨ s=4) (hn : M.diagram.m=30) (T : Sides M C eight K)
    (two : 2≤(Classification.ThreeEdge.insideSites (original M).val (rawCut M C eight K)).card) :
    Fits (z M C eight K hb) (optimalRadius M.count) (areaCharge s):=by
  let D:=(original M).val
  let G:=rawCut M C eight K
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (show 1<(Classification.ThreeEdge.insideSites D G).card by dsimp only [D,G];omega)
  have hi : C.inside+1<D.B:=by change D.B=16 at hb;omega
  have count:=Classification.ThreeEdge.two_inside_count D (Nat.zero_lt_succ _) hi G hx hy ne
  apply residual_bill M C eight K hb s (33-s) size width hn T
  change 39≤(Classification.ThreeEdge.capFaces D G).card+(33-s)
  omega

theorem sole_bill (s : ℕ) (size : C.inside=s) (width : s=3 ∨ s=4) (hn : M.diagram.m=30) (T : Sides M C eight K) :
    Fits (z M C eight K hb) (optimalRadius M.count) (residualCharge s (35-s)):=by
  let D:=(original M).val
  let G:=rawCut M C eight K
  have hi : C.inside+1<D.B:=by change D.B=16 at hb;omega
  have count:=Classification.ThreeEdge.one_inside_count D (Nat.zero_lt_succ _) hi G T.interior
  apply residual_bill M C eight K hb s (35-s) size width hn T
  change 39≤(Classification.ThreeEdge.capFaces D G).card+(35-s)
  omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell Priced arc minimum_price)
open DiskCovering.Geometry.Basic (cross dot sqNorm vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open scoped BigOperators
noncomputable section

private theorem trig : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (28/100) (276/1000) 1=true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (13/40) 0 (32/100)=true:=by native_decide

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

private theorem window (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C : MinimumCell M w) (six : C.band=.six) (one : C.inside=1) :
    let θ:=sweep M C.first 3
    28/100≤θ ∧ θ≤13/40 ∧ 276/1000≤Real.sin θ ∧ Real.sin θ≤32/100:=by
  let θ:=sweep M C.first 3
  have count : (original M).val.B=16:=M.trace_initial.symm ▸ hb
  have upper : θ<13/40:=by simpa [Priced,six,one,θ] using minimum_price M hb S C
  have pos : 0<sweep M C.first (C.inside+2):=DiskCovering.N30.Lower.B16.LongCells.LimitPins.sweep_pos M C.first _ C.room (by omega)
  have two : 2≤(original M).val.B:=by omega
  have left:=(Finset.mem_filter.mp C.isolatedL).2
  have right:=(Finset.mem_filter.mp C.isolatedR).2
  have H:=S.pins.balanced
  have short:=(S.gap C.first _ C.room C.gap).1
  have sign:=turn_of_isolated_ends M H C.first (C.inside+2) C.room two left right short C.loadL C.loadR C.gap
  obtain ⟨_,_,_,_,_,_,budget⟩:=window_projection M H C.first C.inside C.pairs C.room two C.loadL C.loadR
    left right pos short.le C.points C.ends C.legs ⟨sign,C.cone⟩
  have low : optimalRadius M.count≤(original M).val.rho:=csInf_le (feasible_bddBelow _) ⟨_,Classification.LimitDiagram.sites_cover (original M)⟩
  have alpha:=B15.PositiveCells.alpha_bound (by linarith only [M.above_fifth])
    (low.trans_lt ((original M).val.rho_lt.trans radius_lt_upperRadius))
  rw [count,one] at budget
  norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] at budget
  have minAngle : 28/100≤θ:=by dsimp [θ];linarith only [alpha,budget,Real.pi_gt_d4]
  have t1:=(DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ trig.1).1
  have t2:=(DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ trig.2).2
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at t1 t2
  refine ⟨minAngle,upper.le,?_ ,?_⟩
  · have h:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos])
      (by linarith only [upper,Real.pi_gt_three]) minAngle
    linarith only [t1,h]
  · have h:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [minAngle,Real.pi_pos])
      (by linarith only [Real.pi_gt_three]) upper.le
    linarith only [t2,h]

theorem impossible (hb : M.diagram.B=16) (hn : M.diagram.m≤30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C : MinimumCell M w) (six : C.band=.six) : C.inside≠1:=by
  intro one
  let s:=scaled M
  let i:=C.first
  let k (n : ℕ):=afterPin M i n
  let j:=k 3
  let θ:=sweep M i 3
  let q:=s.Q
  let o:=s.q i
  let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
  let F:=coord q θ o
  let v (a : Fin 7):=F (p a)
  let a:=F (s.q (k 1))
  let b:=F (s.q (k 2))
  let arc (n : ℕ):=assignedArc M (k n)
  have span : C.inside+2=3:=by omega
  have nm:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C six
  have Q0 : 0<q:=zero_lt_one.trans (admissible M).1
  have rlow : 0<optimalRadius M.count:=by linarith only [M.above_fifth]
  have low : optimalRadius M.count≤(original M).val.rho:=csInf_le (feasible_bddBelow _) ⟨_,Classification.LimitDiagram.sites_cover (original M)⟩
  have U:=low.trans_lt ((original M).val.rho_lt.trans radius_lt_upperRadius)
  have qmin : 55/12≤q:=by
    change 55/12≤(optimalRadius M.count)⁻¹
    apply (le_inv_comm₀ (by norm_num) rlow).mpr
    norm_num [upperRadius,upperRadiusQ] at U ⊢
    linarith only [U]
  have qmax : q≤5:=by
    apply le_of_lt
    change (optimalRadius M.count)⁻¹<5
    apply (inv_lt_comm₀ rlow (by norm_num)).mpr
    simpa only [one_div] using M.above_fifth
  have un : sqNorm o=q^2:=(admissible M).2.1 i
  obtain ⟨lo,hi,sn,sm⟩:=window M hb S C six one
  change 28/100≤θ at lo
  change θ≤13/40 at hi
  have first : p 0=o:=C.ends.1
  have terminal : p 6=s.q j:=by
    change C.points _=_
    rw [show ((6:Fin 7).cast (congrArg (·+1) nm))=Fin.last (2*C.pairs) from Fin.ext nm,C.ends.2,span]
  have r (n : ℕ) : F (s.q (k n))=(q*Real.cos (2*sweep M i n-θ),q*Real.sin (2*sweep M i n-θ)):=
    coord_pin Q0 θ _ _ _ (sweep_frame_any M i n).1 (sweep_frame_any M i n).2
  have at0 : v 0=(q*Real.cos θ,-(q*Real.sin θ)):=by
    change F (p 0)=_
    rw [first]
    have h:=r 0
    simpa only [k,afterPin,Function.iterate_zero_apply,sweep,Finset.range_zero,Finset.sum_empty,
      mul_zero,zero_sub,Real.cos_neg,Real.sin_neg,mul_neg,o] using h
  have at6 : v 6=(q*Real.cos θ,q*Real.sin θ):=by
    change F (p 6)=_
    rw [terminal]
    have h:=r 3
    rwa [show 2*sweep M i 3-θ=θ by change 2*θ-θ=θ;ring] at h
  have two : 2≤(original M).val.B:=by rw [show (original M).val=M.diagram from M.trace_initial,hb];decide
  let H:=S.pins.balanced
  have rightWeight:=C.loadR
  have rightAlone:=(Finset.mem_filter.mp C.isolatedR).2
  rw [span] at rightWeight rightAlone
  obtain ⟨_,u,_,_,u0,u1,_,eu,_,taxL⟩:=end_angles_of_unique M H i C.loadL two (Finset.mem_filter.mp C.isolatedL).2
  obtain ⟨h,_,h0,h1,_,_,eh,_,taxR,_⟩:=end_angles_of_unique M H j rightWeight two rightAlone
  have lastOwner : p 5=s.c (site (.inr (j,false))):=by
    have eq:=(facing_sites M hb S C).last ((5:Fin 6).cast nm) nm
    rwa [span] at eq
  have startOwner : p 1=s.c (site (.inr (i,true))):=(facing_sites M hb S C).first ((0:Fin 6).cast nm) rfl
  have base : endFrame q 1 o o=(q,0):=by
    apply Prod.ext
    · change dot o o/q=q
      apply (div_eq_iff Q0.ne').mpr
      simpa [dot,sqNorm,pow_two] using un
    · simp [endFrame,cross];left;ring
  have sL : rodDelta v 0=(-Real.cos (θ+u),Real.sin (θ+u)):=by
    change vsub (F (p 1)) (F (p 0))=_
    rw [←coord_sub,startOwner,first]
    change rotate θ (endFrame q 1 o (vsub _ o))=_
    rw [frame_sub,eu,base,Real.cos_add,Real.sin_add]
    apply Prod.ext <;> dsimp [rotate,vsub] <;> ring
  have sR : rodDelta v 5=(Real.cos (θ+h),Real.sin (θ+h)):=by
    change vsub (F (p 6)) (F (p 5))=_
    rw [←coord_sub,terminal,lastOwner]
    change rotate θ (endFrame q 1 o (vsub _ _))=_
    have sweepData:=sweep_frame_any M i 3
    rw [second_axis Q0 ((admissible M).2.1 j) sweepData.1 sweepData.2 eh]
    dsimp only [rotate,Prod.fst,Prod.snd]
    rw [show θ+h=(2*θ+h)-θ by ring,Real.cos_sub,Real.sin_sub]
    apply Prod.ext <;> dsimp <;> ring
  have span0 : sweep M i 1=arc 0:=by simp [sweep,arc,k]
  have span2 : sweep M i 2=θ-arc 2:=by
    have t : θ=sweep M i 2+arc 2:=Finset.sum_range_succ _ _
    linarith
  have triple : θ=arc 0+arc 1+arc 2:=by
    change (∑ n∈Finset.range 3,arc n)=_
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  have non (n):0≤arc n:=((assigned_budget M).2 (k n)).1
  have tpos : 0<θ:=by linarith only [lo]
  have tpi : θ≤Real.pi:=by linarith only [hi,Real.pi_gt_three]
  have leftQ:=pin_shift Q0 (non 0) (by linarith only [triple,non 1,non 2] : arc 0≤θ) tpi tpos.le
  have rightQ:=pin_shift Q0 (non 2) (by linarith only [triple,non 0,non 1] : arc 2≤θ) tpi tpos.le
  have ap : a=(q*Real.cos (2*arc 0-θ),q*Real.sin (2*arc 0-θ)):=by simpa only [span0] using r 1
  have bp : b=(q*Real.cos (2*arc 2-θ),-(q*Real.sin (2*arc 2-θ))):=by
    have eq:=r 2
    rwa [span2,show 2*(θ-arc 2)-θ= -(2*arc 2-θ) by ring,Real.cos_neg,Real.sin_neg,mul_neg] at eq
  have prev : previous M j=k 2:=by
    change previous M (afterPin M i (2+1))=_
    rw [after_step,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary]
    exact (finRotate (original M).val.B).symm_apply_apply _
  rw [prev] at taxR
  have endL:=pay_footprint qmin u0.le (by linarith only [u1,Real.pi_pos]) taxL
  have endR:=pay_footprint qmin h0.le (by linarith only [h1,Real.pi_pos]) taxR
  change 2*q*arc 0≤_ at endL
  change 2*q*arc 2≤_ at endR
  have cone (n : Fin 6) : InRodCone (rodDelta v 0) (rodDelta v 5) (rodDelta v n):=by
    have orig:=C.cone (n.cast nm)
    rw [span] at orig
    have m:=coord_cone (Q:=q) (θ:=θ) (o:=o) orig
    change InRodCone (F (vsub _ _)) (F (vsub _ _)) (F (vsub _ _)) at m
    rw [←startOwner] at m
    have h0 : p 0=(scaled M).q C.first:=first
    have h6 : p 6=(scaled M).q (afterPin M C.first 3):=terminal
    have h5 : p 5=(scaled M).c (site (.inr (afterPin M C.first 3,false))):=lastOwner
    rw [←h0,←h6,←h5] at m
    dsimp only [F] at m
    rw [coord_sub,coord_sub,coord_sub] at m
    exact m
  have transform (n : Fin 6) : rodDelta v n=F (rodDelta p n):=(coord_sub _ _ _ _ _).symm
  have unit (n : Fin 6) : sqNorm (rodDelta v n)=1:=by
    rw [transform,coord_norm Q0 un]
    obtain ⟨l,hp,tag|tag⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six n
    · change sqDist (p n.succ) (p n.castSucc)=1
      dsimp only [p]
      rw [tag.1,tag.2];exact unit_of_positive H l hp
    · change sqDist (p n.succ) (p n.castSucc)=1
      dsimp only [p]
      rw [tag.1,tag.2,sqDist_swap];exact unit_of_positive H l hp
  have turn (a b : Fin 6) (ab : a≤b) : cross (rodDelta v a) (rodDelta v b)≤0:=by
    rw [transform,transform,coord_cross Q0 un]
    exact C.order.clockwise (a.cast nm) (b.cast nm) ab
  have posCos:=Real.cos_pos_of_mem_Ioo (show θ∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
    constructor <;> linarith only [tpos,hi,Real.pi_gt_three])
  have mid (n : Fin 6) : Real.sin θ≤(rodDelta v n).2:=by
    apply in_cone_height (by linarith only [sn]) (unit 0) (unit 5) (unit n) _ _ (cone n)
    · rw [sL];exact end_sin tpos hi u0.le u1.le
    · rw [sR];exact end_sin tpos hi h0.le h1.le
  have readL : k 1=(original M).val.boundary.next i:=after_step M i 0
  have readR : k 2=(original M).val.boundary.next ((original M).val.boundary.next i):=by
    rw [show k 2=(original M).val.boundary.next (k 1) from after_step M i 1,readL]
  apply chart v a b sn sm (Real.sin_sq_add_cos_sq θ) posCos qmax at0 at6 unit mid turn
    (by rw [ap];exact leftQ.1) (by rw [bp];exact rightQ.1)
  · dsimp only
    rw [ap,bp,sL,sR]
    dsimp only [Prod.fst,Prod.snd]
    have sep (x : ℝ) : Real.cos θ*Real.sin (θ+x)-Real.sin θ*Real.cos (θ+x)=Real.sin x:=by
      rw [show Real.sin x=Real.sin ((θ+x)-θ) from congrArg Real.sin (by ring),Real.sin_sub];ring
    nlinarith only [leftQ.2,rightQ.2,endL,endR,sep u,sep h]
  · change sqDist (F (s.q (k 1))) (reflectedTip (F (p 3)) (F (p 5)) (F (p 4)))+
        sqDist (F (s.q (k 2))) (reflectedTip (F (p 1)) (F (p 3)) (F (p 2)))≤8
    dsimp only [F]
    rw [←coord_mirror,←coord_mirror,coord_dist Q0 un,coord_dist Q0 un,readL,readR]
    exact (ports M hb hn S C six one).cross_bound

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation B15.PositiveCells.ShellFan
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center)

structure Marked (i : Fin M.diagram.B) (x : Fin M.diagram.m) (m : ℕ) : Prop where
  centered : ∃ s : Fin P.size,P.vertex s=x ∧ width M P full s=2 ∧
    DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P s=i ∧ DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P full s=3 ∧
    ∀ j : Fin (width M P full s),jump M P full s j=if j.val=0 then m else 3-m
  unique : (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.marked M P full).card=1
  total : (∑ s,width M P full s)=15
  others : ∀ s,x≠P.vertex s → ∀ j : Fin (width M P full s),jump M P full s j=1

/-- The two mixed faces of an ear cap occupy consecutive ports at one
original shell. Their jumps are either (2,1) or (1,2) in the original order. -/
theorem from_two (hn : M.diagram.m=30) (hb : M.diagram.B=16) (few : ears M.diagram≤1)
    {i : Fin M.diagram.B} {x : Fin M.diagram.m} (inside : x∈Q M.diagram) {m : ℕ} (middle : m=1 ∨ m=2)
    {f g : M.diagram.Face} (left_face : x∈f.val) (right_face : x∈g.val)
    (firstEdge : (O M.diagram i,O M.diagram (path M.diagram i m))∈directedEdges (positiveTriangle f))
    (lastEdge : (O M.diagram (path M.diagram i m),O M.diagram (path M.diagram i 3))∈directedEdges (positiveTriangle g)) :
    Marked M P full i x m:=by
  let D:=M.diagram
  let span:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P full hb hn.le few
  obtain ⟨a,ca,_,al,ar⟩:=receiver M P full f inside left_face firstEdge
  obtain ⟨b,cb,_,bl,br⟩:=receiver M P full g inside right_face lastEdge
  obtain ⟨s,j⟩:=a
  obtain ⟨t,k⟩:=b
  have st : s=t:=P.vertex.injective (ca.trans cb.symm)
  subst t
  have same:=serial_injective M P full s (ar.trans bl.symm)
  have adjacent:=congrArg Fin.val same
  change j.val+1=k.val at adjacent
  have two : path D i 1≠path D i 2:=by
    intro eq
    have bad:=path_injOn D i (k:=3) (by change 3≤M.diagram.B;omega) (Finset.mem_range.mpr (by decide : 1<3))
      (Finset.mem_range.mpr (by decide : 2<3)) eq
    omega
  have three : path D i 2≠path D i 3:=by
    intro eq
    have bad:=path_injOn D i (k:=4) (by change 4≤M.diagram.B;omega) (Finset.mem_range.mpr (by decide : 2<4))
      (Finset.mem_range.mpr (by decide : 3<4)) eq
    omega
  have val_j : jump M P full s j=m:=by
    change (if right M P full s j=N D (left M P full s j) then 1 else 2)=m
    change left M P full s j=i at al
    change right M P full s j=path D i m at ar
    rw [al,ar]
    rcases middle with e|e <;> rw [e]
    · exact ite_eq_left (path_step D i 0)
    · exact ite_eq_right (fun bad=>two ((path_step D i 0).trans bad.symm))
  have val_k : jump M P full s k=3-m:=by
    change (if right M P full s k=N D (left M P full s k) then 1 else 2)=3-m
    change left M P full s k=path D i m at bl
    change right M P full s k=path D i 3 at br
    rw [bl,br]
    rcases middle with e|e <;> rw [e]
    · exact ite_eq_right (fun bad=>three ((path_step D i 1).trans bad.symm))
    · exact ite_eq_left (path_step D i 2)
  obtain ⟨u,hit⟩ : ∃ u : Fin (width M P full s),jump M P full s u=2:=by
    rcases middle with e|e
    · exact ⟨k,by rw [val_k,e]⟩
    · exact ⟨j,val_j.trans e⟩
  have top:=width_of_mark M P full u hit (span.cap s)
  have js:=j.isLt
  have ks:=k.isLt
  have size : width M P full s=2:=by omega
  have jz : j.val=0:=by omega
  have ko : k.val=1:=by omega
  have starts : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P s=i:=by
    have a0:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.serial_at M P full few s 0 (Nat.zero_le _)
    have read : left M P full s j=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P s:=by
      have h3:=length_three M P full s
      have hw : width M P full s=(star M P full s).length-3:=rfl
      have hlt : j.val<(star M P full s).length-2:=by omega
      have idx : (⟨j.val,hlt⟩ : Fin ((star M P full s).length-2))=⟨0,by omega⟩:=Fin.ext jz
      change site M P full s ⟨j.val,hlt⟩=_
      rw [idx]
      simpa only [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.offset,Finset.range_zero,Finset.sum_empty,path,Function.iterate_zero_apply] using a0
    exact read.symm.trans al
  have all (v : Fin (width M P full s)) : jump M P full s v=if v.val=0 then m else 3-m:=by
    by_cases z : v.val=0
    · rw [ite_eq_left z,show v=j from Fin.ext (z.trans jz.symm),val_j]
    · rw [ite_eq_right z,show v=k from Fin.ext (by have :=v.isLt;omega),val_k]
  have count : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P full s=3:=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sum_steps]
    simp_rw [all]
    let e:=finCongr size
    have move:=e.symm.sum_comp (fun v=>if v.val=0 then m else 3-m)
    change (∑ v : Fin 2,if v.val=0 then m else 3-m)=_ at move
    rw [←move,Fin.sum_univ_two]
    rcases middle with h|h <;> simp [h]
  let Z:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.marked M P full
  have marked : (⟨s,u⟩ : Port M P full)∈Z:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
  have unique : Z.card=1:=le_antisymm (span.ears.le.trans few) (Finset.card_pos.mpr ⟨_,marked⟩)
  have separate (a : Port M P full) (h : a∈Z) : a=⟨s,u⟩:=Finset.card_le_one.mp unique.le _ h _ marked
  have ledger (a : Port M P full) : jump M P full a.1 a.2=1+(if a∈Z then 1 else 0):=by
    rcases jump_shape M P full few a.1 a.2 with ⟨one,_,_⟩|⟨two',_,_⟩ <;>
      simp [Z,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.marked, *]
  have sum : (∑ a : Port M P full,jump M P full a.1 a.2)=Fintype.card (Port M P full)+Z.card:=by
    simp_rw [ledger]
    simp [Finset.sum_add_distrib,Finset.sum_ite_mem]
  have raw : (∑ a : Port M P full,jump M P full a.1 a.2)=16:=
    (Fintype.sum_sigma _).trans (span.ledger.total.trans hb)
  have n : Fintype.card (Port M P full)=∑v,width M P full v:=by simp [Port,Fintype.card_sigma]
  have total : (∑v,width M P full v)=15:=by omega
  refine ⟨⟨s,ca,size,starts,count,all⟩,unique,total,?_⟩
  intro t diff v
  have miss : (⟨t,v⟩ : Port M P full)∉Z:=by
    intro member
    have eq:=congrArg Sigma.fst (separate _ member)
    exact diff (ca.symm.trans (congrArg P.vertex eq.symm))
  exact (ledger ⟨t,v⟩).trans (by simp [miss])

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar
open DiskCovering.N30.Lower.B16.OneEar (Shape key)

def table := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists DiskCovering.N30.Lower.B16.OneEar.Shape.valid [⟨DiskCovering.N30.Lower.B16.OneEar.Block000.body.1,DiskCovering.N30.Lower.B16.OneEar.Block000.shapes_valid⟩]

def choices : Std.HashMap ℕ (ℕ × ℕ) := Std.HashMap.ofList DiskCovering.N30.Lower.B16.OneEar.Block000.body.2

/-- A selected row carries its actual index and the agreement of both end
words, or of the complete walk, in the original orientation recorded here. -/
structure Installation (tight : Bool) (k d : ℕ) (w : List ℕ) where
  index : Fin table.val.size
  shape : Shape
  flip : Bool
  registered : table.val.get index=shape
  mounted : shape.matches tight k d w flip=true
  projected : Strip.shapeCheck d (if flip then w.reverse else w) shape=true

def lookup (tight : Bool) (k d : ℕ) (w : List ℕ) : Option (Installation tight k d w) := do
  let assignment←choices[key w]?
  let proposal:=if tight then assignment.2 else assignment.1
  let i:=proposal/2
  let flip:=decide (proposal%2=1)
  if hi : i<table.val.size then
    let addr : Fin table.val.size:=⟨i,hi⟩
    let s:=table.val.get addr
    if fits : s.matches tight k d w flip=true then
      if chart : Strip.shapeCheck d (if flip then w.reverse else w) s=true then
        some ⟨addr,s,flip,rfl,fits,chart⟩ else none
    else none
  else none

def accepted (k d : ℕ) :=
  ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.words (k-1) (14-d)).filter (fun w=>decide (d≠0 ∨ w≤w.reverse))).all
    (fun w=>(lookup false k d w).isSome && (lookup true k d w).isSome)

set_option maxRecDepth 100000 in
private theorem all_representatives : [10,11,12].all (fun k=>[0,1].all (accepted k))=true := by
  native_decide

theorem registered {k d : ℕ} {w : List ℕ} (size : 10≤k ∧ k≤12) (side : d≤1)
    (word : w∈DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.words (k-1) (14-d)) (canonical : d=0 → w≤w.reverse) (tight : Bool) :
    Nonempty (Installation tight k d w) := by
  have K : k∈[10,11,12] := by simp;omega
  have D : d∈[0,1] := by simp;omega
  have all:=List.all_eq_true.mp (List.all_eq_true.mp all_representatives _ K) _ D
  have hits:=List.all_eq_true.mp all w (List.mem_filter.mpr ⟨word,decide_eq_true (or_iff_not_imp_left.mpr
    (fun h=>canonical (not_not.mp h)))⟩)
  obtain ⟨four,tightRow⟩:=Bool.and_eq_true_iff.mp hits
  cases tight
  · exact ⟨(lookup false k d w).get four⟩
  · exact ⟨(lookup true k d w).get tightRow⟩

open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)

def Subscribed : Prop :=
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z
  DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.Reduced M P T.full Z ∧ ∀ tight,Nonempty (Installation tight P.size q.1 q.2)

theorem physical (hm : M.diagram.m≤30) (hb : M.diagram.B=16) (one : ears M.diagram=1) :
    DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.Triple M P T.full Z ∨ Subscribed M P T Z := by
  rcases DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.divide M P T.full Z hm hb one with high|low
  · exact Or.inl high
  · have hlow:=low
    obtain ⟨bound,word,canonical,_⟩:=low
    exact Or.inr ⟨hlow,registered T.sizes bound word canonical⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.FourChart
open DiskCovering.Geometry.Basic (vsmul)
open DiskCovering.Geometry.Circle (sqDist_scale)

open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumWeights Classification.MinimumStress Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price LongCells.Double LongCells.Double.Source
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

/-- The common squared length of the two responsibility rods, also at an
unloaded switch. Its value can be strictly below the common radius square. -/
def switchCost (i : Fin (((original M).val).B)) :=
  sqDist (originalPin M i) (originalCenter M ((((original M).val).boundary.owner) i))

private theorem raw_cost (i : Fin (((original M).val).B)) (b : Bool) :
    sqDist (originalPin M i) (originalCenter M (site (.inr (i,b))))=switchCost M i := by
  cases b
  · rfl
  · have same:=le_antisymm
      (tip_nearest M (.inr (i,true)) (site (.inr (i,false))))
      (tip_nearest M (.inr (i,false)) (site (.inr (i,true))))
    unfold switchCost
    rw [←world_pin,←world_site,←world_site]
    change sqDist (vsmul (optimalRadius M.count) _) (vsmul (optimalRadius M.count) _)=
      sqDist (vsmul (optimalRadius M.count) _) (vsmul (optimalRadius M.count) _)
    rw [sqDist_scale,sqDist_scale]
    exact congrArg (fun x=>(optimalRadius M.count)^2*x) same

theorem switch_cost_tight {i : Fin (((original M).val).B)}
    (loaded : sqDist ((scaled M).q i) ((scaled M).c (site (.inr (i,false))))=1) :
    switchCost M i=(optimalRadius M.count)^2 := by
  unfold switchCost
  rw [←world_pin,←world_site]
  change sqDist (vsmul (optimalRadius M.count) _) (vsmul (optimalRadius M.count) _)=_
  rw [sqDist_scale]
  change (optimalRadius M.count)^2*sqDist ((scaled M).q i) ((scaled M).c (site (.inr (i,false))))=_
  rw [loaded,mul_one]

/-- The two physical edges ending at either chart pin read the same original
switch value. Reflection reverses their roles while retaining that value. -/
theorem both_edges (hb : (((original M).val).B)=16) (a : Fin 16) (rev : Bool) (y : Site→Point) (i : Fin 16) :
    let z:=circleChart M hb a rev y
    sqDist (z (pin i.val)) (z (own i.val))=switchCost M (idx M hb a rev i) ∧
    sqDist (z (pin (i+1).val)) (z (own i.val))=switchCost M (idx M hb a rev (i+1)) := by
  let E:=edge M hb a rev i
  let F:=(((original M).val).boundary.next) E
  let J:=idx M hb a rev
  obtain ⟨l,r⟩:=positions M hb a rev i
  change J i=(if rev then F else E) at l
  change J (i+1)=(if rev then E else F) at r
  dsimp only
  rw [on_pin,on_pin,on_owner]
  change sqDist (reflect rev (originalPin M (J i))) (reflect rev (originalCenter M ((((original M).val).boundary.owner) F)))=_ ∧
    sqDist (reflect rev (originalPin M (J (i+1)))) (reflect rev (originalCenter M ((((original M).val).boundary.owner) F)))=_
  change _=switchCost M (J i) ∧ _=switchCost M (J (i+1))
  rw [reflect_dist,reflect_dist,l,r]
  cases rev
  · exact ⟨raw_cost M E true,raw_cost M F false⟩
  · exact ⟨raw_cost M F false,raw_cost M E true⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.FourChart
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.OwnerWindows
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan
open B18.CappedArc (Row)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure (Pin)
variable {k:ℕ} [NeZero k]

def close (b:Pin) (w:List ℕ) := DiskCovering.N30.Lower.B17.Base16.B16.ExtraFanPrices.rows.foldl (stage (k:=k) b w) (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.close (k:=k) b w)
@[no_expose] def consistent (b:Pin) (w:List ℕ) := let q:=close (k:=k) b w
  (List.finRange 16).all fun i=>decide (0≤bound q i i)

noncomputable section
theorem extended {b:Pin} {w:List ℕ} (F:Collar (k:=k) b w) {q:Matrix} (h:Valid F q) :
    Valid F (DiskCovering.N30.Lower.B17.Base16.B16.ExtraFanPrices.rows.foldl (stage (k:=k) b w) q) := by
  suffices run : ∀(rs:List Row)(v:Matrix), (∀r∈rs,r.check=true) → Valid F v →
      Valid F (rs.foldl (stage (k:=k) b w) v) from
    run _ _ (List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.ExtraFanPrices.accepted.2) h
  intro rs
  induction rs with
  | nil => exact fun _ _ z=>z
  | cons r rs ih =>
    exact fun v members z=>
      ih _ (fun t ht=>members t (List.mem_cons_of_mem _ ht))
        (stage_valid_checked F r (members r List.mem_cons_self) z)

theorem consistent_source {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
    [NeZero P.size] (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hb:M.diagram.B=16) (hm:M.diagram.m≤30)
    (zero:ears M.diagram=0) :
    consistent (k:=P.size) ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full)=true := by
  obtain ⟨A,profile⟩:=physical M P T hb hm zero
  have initialA:=initial_valid A (fun i j=>by
    rw [profile,profile]
    have h:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.matrix_bounds M P T hb hm i j
    simpa only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.scaled,mul_sub,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.origin] using h)
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  have price:=extended A (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.all_from A initialA) i i
  rw [sub_self,mul_zero] at price
  exact_mod_cast price

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch

def rows := unpackScaled payload

set_option maxRecDepth 100000 in
theorem accepted : rows.length=8224 ∧ rows.all checkedBudget=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData
end
