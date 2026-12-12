module

public import DiskCovering.N28.Lower.B17.Several.Chord

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N28.Lower.B17.FanSpan (rotate rotate_next)
open DiskCovering.N28.Lower.B17.FourCut (row row_edge row_members)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

abbrev I:=Fin 17
def site (h : C.count=17) (a : Fin C.count) (i : I):=C.owner (rotate h a i)
def corners (i : I) : Finset I:={i,i+1,i+2}
def sidesAt (i : I) : Finset (I×I):={(i,i+1),(i+1,i+2),(i+2,i)}
def key (i : I) (kind : Fin 3) : Finset I:=
  if kind=0 then corners i else if kind=1 then {i-1,i+1} else {i,i+1}

private theorem cyclic :
    (∀ i j : I,(i,i+2)∉sidesAt j) ∧
    (∀ i j : I,(i,i+1)∈sidesAt j → i=j ∨ i=j+1) ∧
    (∀ i j : I,i+2≠j ∨ i≠j+1) ∧
    (∀ i : I,i≠i+1 ∧ i≠i+2) ∧
    (∀ i j : I,∀ k l : Fin 3,key i k=key j l → i=j) ∧
    (∀ i j : I,corners i=corners j → i=j) :=by decide +kernel

variable (h : C.count=17) (a : Fin C.count)
def Starts (i : I) :=∃ f : OwnerFace d,Corner f.val (site h a i) (site h a (i+1)) (site h a (i+2))
def marks : Finset I:=Finset.univ.filter (Starts h a)
theorem mark {i : I} : i∈marks h a ↔ Starts h a i :=by simp [marks]
def pick {i : I} (m : i∈marks h a) : OwnerFace d:=(mark h a |>.mp m).choose
theorem corner {i : I} (m : i∈marks h a) : Corner (pick h a m).val
    (site h a i) (site h a (i+1)) (site h a (i+2)) :=(mark h a |>.mp m).choose_spec

theorem labels : Function.Injective (site h a):=C.owner_injective.comp (rotate h a).injective
def pairMap (e : I×I) := (site h a e.1,site h a e.2)
theorem pairInj : Function.Injective (pairMap h a) :=by
  intro e f eq
  exact Prod.ext (labels h a (congrArg Prod.fst eq)) (labels h a (congrArg Prod.snd eq))
theorem vertices {f : OwnerFace d} {i : I}
    (v : Corner f.val (site h a i) (site h a (i+1)) (site h a (i+2))) :
    f.val.val=(corners i).image (site h a) :=by simp [corners,v.vertices]
theorem edgeSet {f : OwnerFace d} {i : I}
    (v : Corner f.val (site h a i) (site h a (i+1)) (site h a (i+2))) :
    sides f.val=(sidesAt i).image (pairMap h a):=by simp [sidesAt,pairMap,v.edges]
theorem located (hn : NormalizedCover d upperRadius) (f : OwnerFace d) :
    ∃ i : I, Corner f.val (site h a i) (site h a (i+1)) (site h a (i+2)) :=by
  obtain ⟨x,X⟩:=ears hn h f
  obtain ⟨i,rfl⟩:=(rotate h a).surjective x
  have two : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  exact ⟨i, by simpa only [Classification.OwnerEarPairs.Consecutive, site, rotate_next, two] using X⟩

theorem mark_count (hn : NormalizedCover d upperRadius) : (marks h a).card=Fintype.card (OwnerFace d) :=by
  let get : (marks h a)→OwnerFace d:=fun i=>pick h a i.property
  have inject : Function.Injective get:=by
    intro i j eq
    have b:=congrArg (fun z : OwnerFace d=>z.val.val) eq
    change (pick h a i.property).val.val=(pick h a j.property).val.val at b
    rw [vertices h a (corner h a i.property),vertices h a (corner h a j.property)] at b
    exact Subtype.ext (cyclic.2.2.2.2.2 _ _ (Finset.image_injective (labels h a) b))
  have onto : Function.Surjective get:=by
    intro f
    obtain ⟨i,v⟩:=located h a hn f
    let m: i∈marks h a:=(mark h a).mpr ⟨f,v⟩
    refine ⟨⟨i,m⟩,Subtype.ext (Subtype.ext ?_)⟩
    exact (vertices h a (corner h a m)).trans (vertices h a v).symm
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective get ⟨inject,onto⟩)

theorem space (hn : NormalizedCover d upperRadius) {i : I} (m : i∈marks h a) : i+1∉marks h a :=by
  intro n
  have v := corner h a m
  have w := corner h a n
  have two : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  have eq := directed_edge_unique hn (pick h a m).val (pick h a n).val (site h a (i+1),site h a (i+2))
    (by change _ ∈ sides _; rw [v.edges]; simp)
    (by change _ ∈ sides _; rw [w.edges, two]; simp)
  have flat:=congrArg Subtype.val eq
  rw [vertices h a v,vertices h a w] at flat
  exact (cyclic.2.2.2.1 i).1 (cyclic.2.2.2.2.2 _ _ (Finset.image_injective (labels h a) flat))

theorem has_seam (hn : NormalizedCover d upperRadius) {i : I} (m : i∈marks h a) :
    ∃ f : VoronoiFace d,(site h a i,site h a (i+2))∈sides f :=by
  let v:=site h a
  have back:(v (i+2),v i)∈allEdges (Finset.univ : Finset (VoronoiFace d)) sides:=
    Finset.mem_biUnion.mpr ⟨(pick h a m).val, Finset.mem_univ _, by
      dsimp only [v]
      rw [(corner h a m).edges]
      simp⟩
  have forward : (v i,v (i+2))∈allEdges (Finset.univ : Finset (VoronoiFace d)) sides:=by
    by_contra absent
    have rim : (v (i+2),v i)∈outerEdges C:=by
      rw [←full_boundary_eq_outer C hn (by norm_num [upperRadius,upperRadiusQ])]
      exact Finset.mem_filter.mpr ⟨back,absent⟩
    obtain ⟨x,_,eq⟩:=Finset.mem_image.mp rim
    obtain ⟨j,rfl⟩:=(rotate h a).surjective x
    have b:=C.owner_injective (congrArg Prod.fst eq)
    have e:=C.owner_injective (congrArg Prod.snd eq)
    change C.next (rotate h a j)=rotate h a i at e
    rw [rotate_next] at e
    exact (cyclic.2.2.1 i j).elim (fun n=>n ((rotate h a).injective b).symm) (fun n=>n ((rotate h a).injective e).symm)
  obtain ⟨f,_,hf⟩:=Finset.mem_biUnion.mp forward
  exact ⟨f,hf⟩

def seam (hn : NormalizedCover d upperRadius) {i : I} (m : i∈marks h a):= (has_seam h a hn m).choose
theorem seam_edge (hn : NormalizedCover d upperRadius) {i : I} (m : i∈marks h a) :
    (site h a i,site h a (i+2))∈sides (seam h a hn m) :=(has_seam h a hn m).choose_spec

private theorem unmap {i j t : I} {f : OwnerFace d}
    (v : Corner f.val (site h a t) (site h a (t+1)) (site h a (t+2)))
    (side : (site h a i,site h a j)∈sides f.val) : (i,j)∈sidesAt t :=by
  rw [edgeSet h a v] at side
  obtain ⟨z,hz,eq⟩:=Finset.mem_image.mp side
  exact pairInj h a (show pairMap h a z=pairMap h a (i,j) from eq) ▸ hz

theorem seam_owners (hn : NormalizedCover d upperRadius) {i : I} (m : i∈marks h a) :
    Classification.OuterEar.ownerSet (seam h a hn m)={site h a i,site h a (i+2)} :=by
  have side:=seam_edge h a hn m
  obtain ⟨_,_,l,r,_⟩:=directed_edge_owners hn _ side
  apply Classification.OuterEar.two _ l r ((rotate h a).injective.ne (cyclic.2.2.2.1 i).2)
  intro orig
  let f:OwnerFace d:=⟨seam h a hn m,orig⟩
  obtain ⟨t,v⟩:=located h a hn f
  exact cyclic.1 i t (unmap h a v side)

theorem ordinary_owners (hn : NormalizedCover d upperRadius) (i : I)
    (m : i∉marks h a) (n : i-1∉marks h a) :
    Classification.OuterEar.ownerSet (row hn (rotate h a i))={site h a i,site h a (i+1)} :=by
  have side:=row_edge hn (rotate h a i)
  rw [rotate_next] at side
  obtain ⟨_,_,l,r,_⟩:=directed_edge_owners hn _ side
  apply Classification.OuterEar.two _ l r ((rotate h a).injective.ne (cyclic.2.2.2.1 i).1)
  intro orig
  let f:OwnerFace d:=⟨row hn (rotate h a i),orig⟩
  obtain ⟨t,v⟩:=located h a hn f
  have mt: t∈marks h a:=(mark h a).mpr ⟨f,v⟩
  rcases cyclic.2.1 i t (unmap h a v side) with eq|eq
  · exact m (eq.symm ▸ mt)
  · exact n (by simpa only [eq,add_sub_cancel_right] using mt)

def charge (hn : NormalizedCover d upperRadius) (i : I) : VoronoiFace d:=
  if m:i∈marks h a then (pick h a m).val else if n:i-1∈marks h a then seam h a hn n else row hn (rotate h a i)
def kind (i : I) : Fin 3:=if i∈marks h a then 0 else if i-1∈marks h a then 1 else 2

theorem charged_keys (hn : NormalizedCover d upperRadius) (i : I) :
    Classification.OuterEar.ownerSet (charge h a hn i)=(key i (kind h a i)).image (site h a) :=by
  by_cases m:i∈marks h a
  · simp only [charge,kind,m,dite_eq_left,ite_true,key,Classification.OuterEar.ownerSet,
      Finset.inter_eq_left.mpr (pick h a m).property]
    exact vertices h a (corner h a m)
  by_cases n:i-1∈marks h a
  · have next : i - 1 + 2 = i + 1 := by
      rw [show (2 : I) = 1 + 1 from rfl, ←add_assoc, sub_add_cancel]
    simp [charge,kind,key,m,n,seam_owners h a hn n,next]
  · simp [charge,kind,key,m,n,ordinary_owners h a hn i m n]

theorem charged_injective (hn : NormalizedCover d upperRadius) : Function.Injective (charge h a hn) :=by
  intro i j eq
  have k:=congrArg Classification.OuterEar.ownerSet eq
  rw [charged_keys h a hn i,charged_keys h a hn j] at k
  exact cyclic.2.2.2.2.1 i j _ _ (Finset.image_injective (labels h a) k)
end
end DiskCovering.N28.Lower.B17.Several
