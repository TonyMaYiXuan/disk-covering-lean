module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
public import DiskCovering.N29.Lower.B17.ChordOverlay
meta import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
meta import DiskCovering.N29.Lower.B17.ChordOverlay

@[expose] public section

/-! The actual interior-neighbor lower bound is applied at a genuine generic
approximant with private sites. Its face labels and boundary labels agree with
the recurrent labelled diagram. The 39 distinct faces are complete by Euler
counting. Thus even a degeneration at the original sites causes no loss. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

def raw (w : List Int) (j : Fin 39) : Finset (Fin 29) :=
  ((faceSites faces w).getD j.val []).toFinset.image site

def faceSet (w : List Int) := Finset.univ.image (raw w)

def star (F : Finset (Finset (Fin 29))) (a : Fin 29) : Finset (Fin 29) :=
  ((F.filter (fun f => a ∈ f)).biUnion id).erase a

def tip (w : List Int) : Option (Fin 29) :=
  if w.getD 1 0 = w.getD 2 0 then some 18 else
  if w.getD 4 0 = w.getD 5 0 then some 21 else none

private theorem relabel_triangle {n : Nat} (label : Fin 29 ↪ Fin n) (w : List Int) (j : Fin 39) :
    (raw w j).map label = labelledTriangle label ((faceSites faces w).getD j.val []) := by
  simp only [raw,labelledTriangle,Finset.map_eq_image,Finset.image_image,Function.comp_def]

theorem faces_complete {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29)
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (ct : (faceSet w).card = 39)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    (faceSet w).image (Finset.map label) = K.1 := by
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    simpa only [relabel_triangle] using actualFaces j
  · have hb : (positiveOwners d).card = 17 := by
      rw [← order.2.1,Finset.card_image_of_injective _ order.1]
      simp
    rw [Finset.card_image_of_injective _ (Finset.map_injective label),ct]
    have count := freq.face_count
    omega

private theorem neighbors_in_labelled_star {n : Nat} {e : Fin n → Point} {rho : ℝ}
    (h : Geometry.Radial.RadialNormalization.NormalizedCover e rho) (F : Finset (Finset (Fin 29)))
    (label : Fin 29 ↪ Fin n) (v : Fin 29) (hi : label v ∉ unitBoundaryCells e)
    (faces : F.image (Finset.map label) = voronoiFaces e) :
    Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors e (label v) ⊆ (star F v).map label := by
  intro j hj
  obtain ⟨f,hif,hjf⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face h hi hj
  have hf : f.val ∈ F.image (Finset.map label) := faces.symm ▸ f.property
  obtain ⟨s,hs,heq⟩ := Finset.mem_image.mp hf
  rw [← heq] at hif hjf
  obtain ⟨u,hu,uj⟩ := Finset.mem_map.mp hjf
  have earlier : v∈s := (Finset.mem_map' label).mp hif
  have different : u≠v := by
    intro same
    have eq : label v=j := by simpa only [same] using uj
    exact Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.self_not_neighbor e (label v) (eq.symm ▸ hj)
  exact Finset.mem_map.mpr ⟨u, Finset.mem_erase.mpr
    ⟨different, Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨hs,earlier⟩,hu⟩⟩, uj⟩

/-- The entire physical classification input is the actual owner cycle,
the original marked face slots, and the cap on the number of physical sites. -/
theorem exclude_star {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {label : Fin 29 ↪ Fin n} {w : List Int} {v : Fin 29}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1)
    (hinterior : 17 ≤ v.val) (ct : (faceSet w).card=39) (low : (star (faceSet w) v).card < 4) : False := by
  classical
  have all := faces_complete freq hn order ct actualFaces
  obtain ⟨ε,_,_,e,_,ha,_,hfaces,_⟩ := freq 1 (by norm_num)
  have normal : Geometry.Radial.RadialNormalization.NormalizedCover e (r+2*ε) := ha.normalized
  have hi : label v ∉ unitBoundaryCells e := by
    rw [ha.boundary_labels,← order.2.1]
    intro hm
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    have same := label.injective (show label (site j.val) = label v from hj)
    have hs : (site j.val).val = j.val := Nat.mod_eq_of_lt (by omega : j.val < 29)
    have hv := congrArg Fin.val same
    omega
  have hd := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four normal ha.privatePoints (label v) hi
  have sub := neighbors_in_labelled_star normal (faceSet w) label v hi (all.trans hfaces.symm)
  have bound := Finset.card_le_card sub
  rw [Finset.card_map] at bound
  omega

private def verified (w : List Int) : Bool :=
  match tip w with
  | none => true
  | some v => decide (17 ≤ v.val ∧ (faceSet w).card = 39 ∧ (star (faceSet w) v).card < 4)

private theorem checked : words.zipIdx.all (fun a =>
    !DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlay.remaining a.2 || verified a.1) = true := by native_decide

theorem no_tip_at_remaining {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {label : Fin 29 ↪ Fin n} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1)
    (hit : words[i]? = some w) (remaining : DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlay.remaining i = true) : tip w = none := by
  have each := List.all_eq_true.mp checked (w,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  have good : verified w = true := by simpa [remaining] using each
  cases hv : tip w with
  | none => rfl
  | some v =>
    obtain ⟨iv,ct,small⟩ := of_decide_eq_true (show decide
      (17 ≤ v.val ∧ (faceSet w).card=39 ∧ (star (faceSet w) v).card<4) = true by
        simpa [verified,hv] using good)
    exact (exclude_star freq hn order actualFaces iv ct small).elim

def remaining (w : List Int) (i : Nat) : Bool :=
  DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlay.remaining i && (tip w).isNone

theorem remaining_count : (words.zipIdx.filter (fun a => remaining a.1 a.2)).length = 6514 := by
  native_decide

theorem remaining_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1)
    (far : (3609/800 : ℝ)*max (length (d (label (site 27)))) (length (d (label (site 28)))) ≤ 3609/800-3)
    (total : (3609/800 : ℝ)*(length (d (label (site 27)))+length (d (label (site 28)))) ≤ 2) :
    ∃ i, words[i]? = some w ∧ remaining w i = true := by
  obtain ⟨i,hit,unpaid⟩ := DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlay.remaining_original_word freq cover cap hw H actualFaces far total
  have hz := no_tip_at_remaining freq hn order actualFaces hit unpaid
  exact ⟨i,hit,by simp [remaining,unpaid,hz]⟩

end DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree
