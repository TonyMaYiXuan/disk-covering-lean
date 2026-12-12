module

public import DiskCovering.N26.Lower.Residual.FanTopology
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.FanTopology
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

def darts {m : ℕ} (rev : Bool) (s : ℕ → Fin m) (t : Face) : List (Fin m × Fin m) :=
  [(s t.a,s t.b),(s t.b,s t.c),(s t.c,s t.a)].map (orientPair rev)

def orientedTriangle {m : ℕ} {c : Fin m → Point} (rev : Bool) (s : ℕ → Fin m)
    (t : Face) (f : VoronoiFace c) : Prop :=
  (darts rev s t).Perm (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members (directedEdges (positiveTriangle f)))

private theorem triangle_from_edge {m : ℕ} {c : Fin m → Point} {ρ : ℝ}
    (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c ρ) (f : VoronoiFace c) {a b z : Fin m}
    (ab : a≠b) (az : a≠z) (bz : b≠z) (hz : z∈f.val)
    (edge : (a,b) ∈ directedEdges (positiveTriangle f)) :
    [(a,b),(b,z),(z,a)].Perm (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members (directedEdges (positiveTriangle f))) := by
  let t := positiveTriangle f
  obtain ⟨e₂,e₃⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid h f) edge
    ((positiveTriangle_vertices f).symm ▸ hz) az.symm bz.symm
  have ne₁ : (a,b)≠(b,z) := fun e => ab (congrArg Prod.fst e)
  have ne₂ : (a,b)≠(z,a) := fun e => az (congrArg Prod.fst e)
  have ne₃ : (b,z)≠(z,a) := fun e => bz (congrArg Prod.fst e)
  let S := ({(a,b),(b,z),(z,a)} : Finset (Fin m × Fin m))
  have sub : S ⊆ directedEdges t := by
    intro v hv
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact edge
    · exact e₂
    · exact e₃
  have size : S.card=3 := by simp [S,ne₁,ne₂,ne₃]
  have limit : (directedEdges t).card≤3 := by
    calc
      _ ≤ ({(t.b,t.c),(t.c,t.a)} : Finset _).card+1 := Finset.card_insert_le _ _
      _ ≤ ({(t.c,t.a)} : Finset _).card+1+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ = _ := by simp
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  apply (List.perm_ext_iff_of_nodup (by simp [ne₁,ne₂,ne₃]) (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.nodup_members _)).2
  intro e
  change _ ↔ e∈(DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members (directedEdges t))
  rw [←eq]
  simp [S]

theorem oriented_of_edge {m : ℕ} {c : Fin m → Point} {ρ : ℝ}
    (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c ρ) (rev : Bool) (site : ℕ → Fin m)
    (t : Face) (f : VoronoiFace c) (ab : site t.a≠site t.b)
    (ac : site t.a≠site t.c) (bc : site t.b≠site t.c) (third : site t.c ∈ f.val)
    (edge : orientPair rev (site t.a,site t.b) ∈ directedEdges (positiveTriangle f)) :
    orientedTriangle rev site t f := by
  cases rev with
  | false => exact triangle_from_edge h f ab ac bc third edge
  | true =>
    have hs := triangle_from_edge h f ab.symm bc ac third edge
    exact ((List.Perm.swap _ _ []).cons _).trans hs

structure Chart {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (t : Faces) where
  reverse : Bool
  arc : Fin 14 ≃ Fin D.B
  cyclic : if reverse then ∀ i, D.boundary.next (arc (finRotate 14 i))=arc i
            else ∀ i, arc (finRotate 14 i)=D.boundary.next (arc i)
  site : ℕ → Fin D.m
  owner : ∀ i : Fin 14, site i.val=D.boundary.owner (arc i)
  face : Fin t.length → D.Face
  distinct : Function.Injective face
  oriented : ∀ j : Fin t.length, orientedTriangle reverse site t[j] (face j)

namespace Chart
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {t : Faces} (T : Chart D t)

def pinIndex (j : ℕ) : Fin 14 := ⟨j%14,by omega⟩

def pin : Fin 14 ≃ Fin D.B := if T.reverse then (finRotate 14).trans T.arc else T.arc

private theorem alternating (i : Fin 14) : if T.reverse then
    D.boundary.next (T.pin (finRotate 14 i))=T.pin i
    else T.pin (finRotate 14 i)=D.boundary.next (T.pin i) := by
  cases hr : T.reverse with
  | false => simpa [hr,pin] using (show ∀ j,T.arc (finRotate 14 j)=D.boundary.next (T.arc j) by simpa [hr] using T.cyclic) i
  | true => simpa [hr,pin] using (show ∀ j,D.boundary.next (T.arc (finRotate 14 j))=T.arc j by simpa [hr] using T.cyclic) (finRotate 14 i)

def node : Label → OriginalNode D
  | .site j => .ownerSite (T.site j)
  | .pin j => .pin (T.pin (pinIndex j))
  | .witness j => if h : j<t.length then .faceWitness (T.face ⟨j,h⟩) else .pin (T.pin 0)

private theorem fin_to_cycle {a b : ℕ} (e : Fin a ≃ Fin b) :
    (List.ofFn e).Perm (List.finRange b) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective e.injective) (List.nodup_finRange b)).2
  intro j
  simp [List.mem_ofFn,e.surjective j]

private theorem ring_perm {α : Type*} (key : ℕ → Label)
    (mapNode : Label → α) (p : Fin D.B → α) (arc : Fin 14 ≃ Fin D.B)
    (tag : ∀ i : Fin 14, mapNode (key i.val)=p (arc i))
    (fwd : if T.reverse then ∀ i, D.boundary.next (arc (finRotate 14 i))=arc i
            else ∀ i, arc (finRotate 14 i)=D.boundary.next (arc i)) :
    ((ring key).map (orientPair T.reverse ∘ endpoints mapNode)).Perm
      (List.ofFn fun j : Fin D.B => (p j,p (D.boundary.next j))) := by
  let st : Fin 14 ≃ Fin D.B := if T.reverse then (finRotate 14).trans arc else arc
  let edge := fun j : Fin D.B => (p j,p (D.boundary.next j))
  have gen : List.range 14 = List.ofFn (fun i : Fin 14 => i.val) := by decide
  have mapped : ((ring key).map (orientPair T.reverse ∘ endpoints mapNode))=List.ofFn (edge ∘ st) := by
    rw [ring,gen,List.map_ofFn,List.map_ofFn]
    congr 1
    funext i
    change orientPair T.reverse (mapNode (key i.val),mapNode (key ((i.val+1)%14))) = _
    rw [← DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,tag,tag]
    cases hr : T.reverse with
    | true =>
      have hx : ∀ i,D.boundary.next (arc (finRotate 14 i))=arc i := by simpa [hr] using fwd
      simp [hr,orientPair,edge,st]
      simpa only [finRotate_apply] using congrArg p (hx i).symm
    | false =>
      have hx : ∀ i,arc (finRotate 14 i)=D.boundary.next (arc i) := by simpa [hr] using fwd
      simp [hr,orientPair,edge,st]
      simpa only [finRotate_apply] using congrArg p (hx i)
  rw [mapped]
  simpa only [List.map_ofFn,←List.ofFn_eq_map] using (fin_to_cycle st).map edge

private theorem mapped_pins : ((ring Label.pin).map (orientPair T.reverse ∘ endpoints T.node)).Perm (pinEdges D) := by
  have alternate : if T.reverse then ∀ i, D.boundary.next (T.pin (finRotate 14 i))=T.pin i
      else ∀ i, T.pin (finRotate 14 i)=D.boundary.next (T.pin i) := by
    cases hr : T.reverse <;> simpa [hr] using T.alternating
  apply T.ring_perm Label.pin T.node (OriginalNode.pin (D := D)) T.pin _ alternate
  intro i
  change OriginalNode.pin (T.pin (pinIndex i.val)) = OriginalNode.pin (T.pin i)
  rw [show pinIndex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

private theorem mapped_owners : ((ring Label.site).map (orientPair T.reverse ∘ endpoints T.node)).Perm
    (siteEdges D (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary)) := by
  let pair := fun j : Fin D.B => (D.boundary.owner j,D.boundary.owner (D.boundary.next j))
  let f := OriginalNode.ownerSite (D := D)
  have h := T.ring_perm Label.site T.node (f ∘ D.boundary.owner) T.arc (fun i => congrArg f (T.owner i)) T.cyclic
  have pinj : Function.Injective pair := fun _ _ eq => D.boundary.owner_injective (congrArg Prod.fst eq)
  have hx : (List.ofFn pair).Perm (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective pinj) (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.nodup_members _)).2
    intro v
    simp [List.mem_ofFn,DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges,pair]
  exact h.trans (by simpa only [List.map_ofFn,siteEdges,Function.comp_def,endpoints,pair,f] using hx.map (endpoints f))

def used : Finset D.Face := Finset.univ.image T.face

private theorem triangles : ((t.flatMap DiskCovering.N26.Lower.Residual.FanTopology.Face.edges).map (orientPair T.reverse ∘ endpoints T.node)).Perm
    (faceEdges D T.used) := by
  let f := fun j : Fin t.length => T.face j
  let sourceEdges := fun j : Fin t.length => (t[j].edges.map (orientPair T.reverse ∘ endpoints T.node))
  let targetEdges := fun z : D.Face => siteEdges D (directedEdges (positiveTriangle z))
  have eq₁ : (t.flatMap DiskCovering.N26.Lower.Residual.FanTopology.Face.edges).map (orientPair T.reverse ∘ endpoints T.node) =
      (List.finRange t.length).flatMap sourceEdges := by
    rw [List.map_flatMap]
    calc
      _ = (List.ofFn (fun j : Fin t.length => t[j.val])).flatMap
          (fun q => q.edges.map (orientPair T.reverse ∘ endpoints T.node)) := by
            rw [List.ofFn_getElem (xs := t)]
      _ = _ := by simp only [List.ofFn_eq_map,List.flatMap_map,Function.comp_def,sourceEdges,Fin.getElem_fin]
  have each (j : Fin t.length) : (sourceEdges j).Perm (targetEdges (f j)) := by
    have hx := (T.oriented j).map (endpoints (OriginalNode.ownerSite (D := D)))
    cases hr : T.reverse <;> simpa [sourceEdges,targetEdges,f,orientedTriangle,DiskCovering.N26.Lower.Residual.FanTopology.Face.edges,darts,orientPair,hr,
      endpoints,node,siteEdges] using hx
  have allf : ((List.finRange t.length).map f).Perm (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members T.used) := by
    rw [← List.ofFn_eq_map]
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective T.distinct) (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.nodup_members _)).2
    intro z
    simp [List.mem_ofFn,used]
  rw [eq₁]
  apply (List.Perm.flatMap_left _ (fun j _ => each j)).trans
  simpa only [List.flatMap_map,faceEdges,targetEdges] using allf.flatMap_right targetEdges

private theorem allowed_rods (a b : Label) (ok : allowed t a b=true) :
    DiskCovering.N26.Lower.Residual.OriginalNode.Incidence D (T.node a) (T.node b) := by
  cases a <;> cases b <;> try exact False.elim (Bool.noConfusion ok)
  case pin.site i j =>
    simp only [allowed] at ok
    obtain ⟨hi,jj⟩ := of_decide_eq_true ok
    let k : Fin 14 := ⟨i,hi⟩
    have hix : pinIndex i=k := Fin.ext (Nat.mod_eq_of_lt hi)
    change DiskCovering.N26.Lower.Residual.OriginalNode.Incidence D (.pin (T.pin (pinIndex i))) (.ownerSite (T.site j))
    rw [hix]
    cases hr : T.reverse with
    | false =>
      have rot : ∀ a,T.arc (finRotate 14 a)=D.boundary.next (T.arc a) := by simpa [hr] using T.cyclic
      rcases jj with hj|hj
      · have owner : T.site i = D.boundary.owner (T.arc k) := T.owner k
        rw [hj,owner]
        simpa [pin,hr] using DiskCovering.N26.Lower.Residual.OriginalNode.Incidence.left (D := D) (T.arc k)
      · rw [hj,←show (finRotate 14 k).val=(i+1)%14 from DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val k,T.owner,rot]
        simpa [pin,hr] using DiskCovering.N26.Lower.Residual.OriginalNode.Incidence.right (D := D) (T.arc k)
    | true =>
      have rot : ∀ a,D.boundary.next (T.arc (finRotate 14 a))=T.arc a := by simpa [hr] using T.cyclic
      rcases jj with hj|hj
      · have owner : T.site i = D.boundary.owner (T.arc k) := T.owner k
        rw [hj,owner,←rot k]
        simpa [pin,hr] using DiskCovering.N26.Lower.Residual.OriginalNode.Incidence.right (D := D) (T.arc (finRotate 14 k))
      · rw [hj,←show (finRotate 14 k).val=(i+1)%14 from DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val k,T.owner]
        simpa [pin,hr] using DiskCovering.N26.Lower.Residual.OriginalNode.Incidence.left (D := D) (T.arc (finRotate 14 k))
  case witness.site i j =>
    simp only [allowed] at ok
    cases hh : t[i]? with
    | none => simp [hh] at ok
    | some q =>
      obtain ⟨hi,hq⟩ := List.getElem?_eq_some_iff.mp hh
      rw [hh] at ok
      have incl : ∀ k ∈ [q.a,q.b,q.c], T.site k ∈ (T.face ⟨i,hi⟩).val := by
        intro k hk
        obtain ⟨neighbour,edge⟩ : ∃ v, (T.site k,v) ∈ directedEdges (positiveTriangle (T.face ⟨i,hi⟩)) := by
          have perm := T.oriented ⟨i,hi⟩
          change (darts T.reverse T.site t[i]).Perm _ at perm
          rw [hq] at perm
          have transport {a b} (he : (a,b)∈darts T.reverse T.site q) :=
            DiskCovering.N26.Lower.Combinatorics.FiniteLabels.mem_members.mp (perm.mem_iff.mp he)
          cases hr : T.reverse <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hk <;>
            rcases hk with rfl|rfl|rfl
          · exact ⟨T.site q.b,transport (by simp [darts,orientPair,hr])⟩
          · exact ⟨T.site q.c,transport (by simp [darts,orientPair,hr])⟩
          · exact ⟨T.site q.a,transport (by simp [darts,orientPair,hr])⟩
          · exact ⟨T.site q.c,transport (by simp [darts,orientPair,hr])⟩
          · exact ⟨T.site q.a,transport (by simp [darts,orientPair,hr])⟩
          · exact ⟨T.site q.b,transport (by simp [darts,orientPair,hr])⟩
        obtain ⟨_,_,hk,_,_,_,_,_⟩ := directed_edge_owners D.normalizedCover _ edge
        exact hk
      have hj : j ∈ [q.a,q.b,q.c] := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using (of_decide_eq_true ok)
      simpa only [node,hi,↓reduceDIte] using
        (DiskCovering.N26.Lower.Residual.OriginalNode.Incidence.corner (D := D) (T.face ⟨i,hi⟩) (T.site j) (incl j hj))

def realization : Realization D t where
  reverse := T.reverse
  node := T.node
  used := T.used
  card := by simp [used,Finset.card_image_of_injective _ T.distinct]
  pins := by exact T.mapped_pins
  owners := by exact T.mapped_owners
  triangles := by exact T.triangles
  pinNode := by intro i _; exact ⟨T.pin (pinIndex i),rfl⟩
  rods := by exact T.allowed_rods

end Chart
end
end DiskCovering.N26.Lower.Residual.FanTopology
