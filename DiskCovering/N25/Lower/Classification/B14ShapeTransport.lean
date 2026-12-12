module

public import DiskCovering.N25.Lower.Classification.B14AnnularActual

@[expose] public section

/-! Removing arithmetic fields preserves every requirement on a numbered
original diagram. A source triangle is identified by its three actual sites,
and a two-site group may repeat the first label. -/

namespace DiskCovering.N25.Lower.Classification.B14ShapeTransport
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.N25.Lower.Classification.B14AnnularForm DiskCovering.N25.Lower.Classification.B14AnnularActual DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ)

def sites (t : Triangle) : List V := [t.1,t.2.1,t.2.2]
def faceSites (v : V → Fin C.m) (t : Triangle) : Finset (Fin C.m) :=
  {v t.1,v t.2.1,v t.2.2}
def activeGeometry (s : Shape) : List Triangle := if s.chargeCore then s.band++s.core else s.band

structure Original (s : Shape) where
  index : I ≃ Fin C.boundary.count
  reverse : Bool
  next : ∀ i,if reverse then C.boundary.next (index (i+1))=index i else index (i+1)=C.boundary.next (index i)
  label : V → Fin C.m
  owners : ∀ i,label (O i)=C.boundary.owner (index i)
  centers : ∀ t∈s.band++s.core,∀v∈sites t,14≤v.val
  common : ∀ t∈s.band++s.core,∃ f : VoronoiFace C.center,faceSites C label t ⊆ f.val
  faces : ∀ t∈activeGeometry s,faceSites C label t∈voronoiFaces C.center
  positive : ∀ t∈activeGeometry s,if reverse then
    0<orient (C.center (label t.2.2)) (C.center (label t.2.1)) (C.center (label t.1))
    else 0<orient (C.center (label t.1)) (C.center (label t.2.1)) (C.center (label t.2.2))
  distinct : ((activeGeometry s).map (faceSites C label)).Nodup

variable {C} {s : Shape} (A : Original C s)

def picked (t : Triangle) : VoronoiFace C.center :=
  if h : t∈activeGeometry s then ⟨_,A.faces t h⟩
  else if h : t∈s.band++s.core then Classical.choose (A.common t h)
    else DiskCovering.N25.Lower.Classification.B14FaceBudget.edgeFace C ⟨0,by have := C.boundary_lower; omega⟩

theorem picked_active {t : Triangle} (h : t∈activeGeometry s) : (picked A t).val=faceSites C A.label t := by
  simp only [picked,dite_eq_left h]

theorem covered {t : Triangle} (ht : t∈s.band++s.core) {v : V} (hv : v∈sites t) :
    A.label v∈(picked A t).val := by
  have hs : A.label v∈faceSites C A.label t := by
    rcases List.mem_cons.mp hv with rfl | hv
    · simp [faceSites]
    rcases List.mem_cons.mp hv with rfl | hv
    · simp [faceSites]
    obtain rfl := List.mem_singleton.mp hv
    simp [faceSites]
  by_cases h : t∈activeGeometry s
  · rwa [picked_active A h]
  · simp only [picked,dite_eq_right h,dite_eq_left ht]
    exact (Classical.choose_spec (A.common t ht)) hs

theorem active_map (r : Row) :
    (active r).map B14AnnularForm.Face.triangle=activeGeometry (footprint r) := by
  by_cases hc : r.corePrice=0 <;> simp [footprint,active,activeGeometry,hc]

def actualPoint (v : V) : Point :=
  if hv : v.val<14 then reflect A.reverse (C.boundary.switch (movedSwitch C A.reverse A.index ⟨v.val,hv⟩))
  else reflect A.reverse (C.center (A.label v))

theorem nodup_input {α β : Type*} (f : α → β) (xs : List α) :
    (xs.map f).Nodup → xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro hn
    have ht := List.nodup_cons.mp hn
    exact List.nodup_cons.mpr ⟨fun hx => ht.1 (List.mem_map.mpr ⟨x,hx,rfl⟩),ih ht.2⟩

include A in
def chart (r : Row) (hs : footprint r=s) : Chart C r := by
  classical
  have ma (f : Face) (hf : f∈r.band++r.core) : f.triangle∈s.band++s.core := by
    rw [←hs]
    change f.triangle∈r.band.map B14AnnularForm.Face.triangle++r.core.map B14AnnularForm.Face.triangle
    rw [←List.map_append]
    exact List.mem_map.mpr ⟨_,hf,rfl⟩
  have act (f : Face) (hf : f∈active r) : f.triangle∈activeGeometry s := by
    rw [←hs,←active_map]
    exact List.mem_map.mpr ⟨_,hf,rfl⟩
  refine ⟨A.index,A.reverse,A.next,A.label,actualPoint A,?_,?_,fun f => picked A f.triangle,
    fun f hf v hv => covered A (ma f hf) hv,?_,fun f hf => A.positive _ (act f hf),?_⟩
  · intro i
    have hi : (Z i).val < 14 := i.isLt
    rw [actualPoint,dite_eq_left hi]
    rfl
  · intro i
    have h : ¬(O i).val<14 := by dsimp only [O]; omega
    simp only [actualPoint,dite_eq_right h,A.owners]
  · intro f hf v hv
    exact dite_eq_right (not_lt.mpr (A.centers _ (ma f hf) v hv))
  · let l := (active r).map B14AnnularForm.Face.triangle
    have hl : l=activeGeometry s := (active_map r).trans (congrArg activeGeometry hs)
    have nd : (l.map (faceSites C A.label)).Nodup := by rw [hl]; exact A.distinct
    have he : (l.map (picked A)).map Subtype.val=l.map (faceSites C A.label) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro t ht
      exact picked_active A (hl ▸ ht)
    have out : (l.map (picked A)).Nodup := by
      exact nodup_input Subtype.val _ (by rw [he]; exact nd)
    simpa only [l,List.map_map,Function.comp_def] using out

end
end DiskCovering.N25.Lower.Classification.B14ShapeTransport
