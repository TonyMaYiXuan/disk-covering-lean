module

public import DiskCovering.N29.Upper.MeshData
public import DiskCovering.N29.Upper.SeamBounds
meta import DiskCovering.N29.Upper.MeshData
meta import DiskCovering.N29.Upper.SeamBounds

@[expose] public section

namespace DiskCovering.N29.Upper.Mesh
open Geometry.Rod (orient triangle_of_halfplanes)
open Geometry.Basic (InTriangle disk_contains_barycentric switching_triangle_covered)

open Geometry.Rod.MeshCertificate
open DiskCovering.N29.Root DiskCovering.N29.Upper.Root Exact.Interval
abbrev I17 := Fin 17

def prev (i : I17) : I17 := ⟨(i.val+16)%17, by omega⟩
def anchorId (i : I17) := 29+i.val

noncomputable def vertex (z : State) (v : Nat) : Point :=
  if h : v < 29 then center z ⟨v,h⟩
  else if h' : v < 46 then anchor z ⟨v-29,by omega⟩ else (0,0)

def vertexBox (v : Nat) : PairBox :=
  if h : v < 29 then centerBox ⟨v,h⟩
  else if h' : v < 46 then anchorBox ⟨v-29,by omega⟩ else (pointBounds 0,pointBounds 0)

theorem encloses_vertex {z : State} (hb : InBox z) (v : Nat) :
    Encloses (vertexBox v) (vertex z v) := by
  by_cases h : v < 29
  · simpa only [vertexBox,vertex,dite_eq_left h] using center_contains hb (⟨v,h⟩ : Fin 29)
  by_cases h' : v < 46
  · simpa only [vertexBox,vertex,dite_eq_right h,dite_eq_left h'] using
      anchor_contains hb (⟨v-29,by omega⟩ : I17)
  simp only [vertexBox,vertex,dite_eq_right h,dite_eq_right h']
  have h0 : Exact.Interval.Contains (pointBounds 0) (0 : ℝ) := by
    simpa only [Rat.cast_zero] using pointBounds_contains 0
  exact ⟨h0, h0⟩

@[simp] theorem vertex_center (z : State) (i : Fin 29) : vertex z i.val = center z i := by
  simp [vertex,i.isLt]

@[simp] theorem vertex_anchor (z : State) (i : I17) : vertex z (anchorId i) = anchor z i := by
  have h : 29+i.val < 46 := by omega
  simp [vertex,anchorId,h]

@[simp] theorem vertex_origin (z : State) : vertex z 46 = (0,0) := by simp [vertex]

def sourceFace (k : Fin 73) : Face :=
  if h : k.val < 39 then
    let f := Root.face ⟨k.val,h⟩
    ⟨f.1.val,f.2.1.val,f.2.2.val⟩
  else
    let i : I17 := ⟨(k.val-39)/2,by omega⟩
    if (k.val-39)%2 = 0 then ⟨(owner (next i)).val,(owner i).val,anchorId i⟩
    else ⟨(owner i).val,anchorId (prev i),anchorId i⟩

def initial : List Face := List.ofFn fun i : I17 =>
  (Geometry.Rod.MeshCertificate.Face.mk 46 (anchorId i) (anchorId (next i))).normalize

theorem exact_endpoint : Geometry.Rod.MeshCertificate.run steps initial = List.ofFn terminal.get := by
  native_decide

def positiveAt (a b c : Nat) : Bool :=
  decide (0 < (areaB (vertexBox a) (vertexBox b) (vertexBox c)).lo)

def nonnegativeAt (a b c : Nat) : Bool := decide (c=a ∨ c=b) || positiveAt a b c

theorem positiveAt_sound {z : State} (hb : InBox z) {a b c : Nat}
    (h : positiveAt a b c = true) : 0 < orient (vertex z a) (vertex z b) (vertex z c) :=
  positive_of_lower (of_decide_eq_true h)
    (cross_contains (minus_contains (encloses_vertex hb b) (encloses_vertex hb a))
      (minus_contains (encloses_vertex hb c) (encloses_vertex hb a)))

theorem nonnegativeAt_sound {z : State} (hb : InBox z) {a b c : Nat}
    (h : nonnegativeAt a b c = true) : 0 ≤ orient (vertex z a) (vertex z b) (vertex z c) := by
  rcases Bool.or_eq_true_iff.mp h with he | hp
  · rcases (of_decide_eq_true he : c=a ∨ c=b) with rfl | rfl <;> simp
  · exact (positiveAt_sound hb hp).le

def stepOK : Step → Bool
  | .insert a b c u => (positiveAt a b c && positiveAt a b u) &&
      (positiveAt b c u && positiveAt c a u)
  | .flip a b c d => (positiveAt a b c && positiveAt a c d) &&
      (positiveAt a b d && positiveAt b c d)
  | _ => false

theorem stepOK_sound {z : State} (hb : InBox z) (s : Step) (h : stepOK s = true) :
    s.Valid (vertex z) := by
  cases s with
  | insert a b c u =>
    simp only [stepOK, Bool.and_eq_true] at h
    exact ⟨positiveAt_sound hb h.1.1,positiveAt_sound hb h.1.2,
      positiveAt_sound hb h.2.1,positiveAt_sound hb h.2.2⟩
  | flip a b c d =>
    simp only [stepOK, Bool.and_eq_true] at h
    exact ⟨positiveAt_sound hb h.1.1,positiveAt_sound hb h.1.2,
      positiveAt_sound hb h.2.1,positiveAt_sound hb h.2.2⟩
  | edge | merge => simp [stepOK] at h

theorem steps_checked : steps.all stepOK = true := by native_decide

def next3 (k : Fin 3) : Fin 3 := ⟨(k.val+1)%3,by omega⟩

def parentOK (k : Fin 75) : Bool :=
  let f := sourceFace (parent.get k)
  let t := terminal.get k
  positiveAt f.a f.b f.c &&
    decide (∀ j l : Fin 3, nonnegativeAt (f.vertex j) (f.vertex (next3 j)) (t.vertex l) = true)

theorem parents_checked : ∀ k, parentOK k = true := by native_decide

theorem in_parent {z : State} (hb : InBox z) (k : Fin 75) {p : Point}
    (h : (terminal.get k).Contains (vertex z) p) :
    (sourceFace (parent.get k)).Contains (vertex z) p := by
  let f := sourceFace (parent.get k)
  let t := terminal.get k
  obtain ⟨hp,ha⟩ := Bool.and_eq_true_iff.mp (parents_checked k)
  have hs : ∀ j l : Fin 3, nonnegativeAt (f.vertex j) (f.vertex (next3 j)) (t.vertex l) = true :=
    of_decide_eq_true ha
  have side (j l : Fin 3) := nonnegativeAt_sound hb (hs j l)
  change InTriangle (vertex z t.a) (vertex z t.b) (vertex z t.c) p at h
  apply triangle_of_halfplanes (positiveAt_sound hb hp)
  · exact (Geometry.Rod.InTriangle.orient_nonneg h) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using side 0 0)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using side 0 1) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using side 0 2)
  · exact (Geometry.Rod.InTriangle.orient_nonneg h) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using side 1 0)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using side 1 1) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using side 1 2)
  · exact (Geometry.Rod.InTriangle.orient_nonneg h) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using side 2 0)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using side 2 1) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using side 2 2)

/-- Each closed origin sector lies in the union of the 73 actual faces. -/
theorem fan_filled {z : State} (hb : InBox z) (i : I17) {p : Point}
    (h : InTriangle (0,0) (anchor z i) (anchor z (next i)) p) :
    ∃ k, (sourceFace k).Contains (vertex z) p := by
  have hi : Geometry.Rod.MeshCertificate.Contains (vertex z) initial p := by
    refine ⟨(Geometry.Rod.MeshCertificate.Face.mk 46 (anchorId i) (anchorId (next i))).normalize,
      List.mem_ofFn.mpr ⟨i,rfl⟩, ?_⟩
    rw [Geometry.Rod.MeshCertificate.Face.contains_normalize]
    simpa [Geometry.Rod.MeshCertificate.Face.Contains] using h
  have ht := Geometry.Rod.MeshCertificate.run_sound steps (vertex z)
    (fun s hs => stepOK_sound hb s (List.all_eq_true.mp steps_checked s hs)) initial hi
  rw [exact_endpoint] at ht
  obtain ⟨f,hf,hp⟩ := ht
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf
  exact ⟨parent.get k,in_parent hb k hp⟩

theorem prev_next : ∀ i : I17, prev (next i) = i := by decide +kernel
theorem next_prev : ∀ i : I17, next (prev i) = i := by decide +kernel

def coreId (i : Fin 39) : Fin 73 := ⟨i.val,by omega⟩
def switchId (i : I17) : Fin 73 := ⟨39+2*i.val,by omega⟩
def singleId (i : I17) : Fin 73 := ⟨40+2*i.val,by omega⟩

theorem source_core : ∀ i, sourceFace (coreId i) =
    ⟨(face i).1.val,(face i).2.1.val,(face i).2.2.val⟩ := by native_decide
theorem source_switch : ∀ i, sourceFace (switchId i) =
    ⟨(owner (next i)).val,(owner i).val,anchorId i⟩ := by native_decide
theorem source_single : ∀ i, sourceFace (singleId i) =
    ⟨(owner i).val,anchorId (prev i),anchorId i⟩ := by native_decide

abbrev Incidences (z : State) : Prop :=
  ∀ i, sqDist (anchor z i) (center z (owner i)) ≤ (z 29)^2 ∧
    sqDist (anchor z i) (center z (owner (next i))) ≤ (z 29)^2

theorem source_covered {z : State} (hb : InBox z) (hk : IsKKT z) (hd : Incidences z)
    (k : Fin 73) {p : Point} (h : (sourceFace k).Contains (vertex z) p) :
    ∃ j, sqDist p (center z j) ≤ (z 29)^2 := by
  by_cases hc : k.val < 39
  · let f : Fin 39 := ⟨k.val,hc⟩
    have he : k = coreId f := Fin.ext rfl
    rw [he,source_core] at h
    apply core_faces_covered z hb hk f p
    simpa [Geometry.Rod.MeshCertificate.Face.Contains] using h
  let i : I17 := ⟨(k.val-39)/2,by omega⟩
  by_cases hp : (k.val-39)%2=0
  · have he : k = switchId i := by apply Fin.ext; dsimp [switchId,i]; omega
    rw [he,source_switch] at h
    have hh : InTriangle (center z (owner (next i))) (center z (owner i)) (anchor z i) p := by
      simpa [Geometry.Rod.MeshCertificate.Face.Contains] using h
    rcases switching_triangle_covered (hd i).2 (hd i).1 hh with h₁ | h₂
    · exact ⟨_,h₁⟩
    · exact ⟨_,h₂⟩
  · have he : k = singleId i := by apply Fin.ext; dsimp [singleId,i]; omega
    rw [he,source_single] at h
    have hh : InTriangle (center z (owner i)) (anchor z (prev i)) (anchor z i) p := by
      simpa [Geometry.Rod.MeshCertificate.Face.Contains] using h
    obtain ⟨w,hw,hs,hx,hy⟩ := hh
    refine ⟨owner i, disk_contains_barycentric w _ _ _ _ hw hs hx hy ?_⟩
    intro l
    fin_cases l
    · simpa [sqDist] using sq_nonneg (z 29)
    · have hprev := (hd (prev i)).2
      rw [next_prev] at hprev
      exact hprev
    · exact (hd i).1

/-- The complete same-root upper implication; the uniform root-box and KKT
hypotheses are the only upstream inputs required. -/
theorem sameRootCover (z : State) (hb : InBox z) (hk : IsKKT z) :
    covers 29 (center z) (z 29) := by
  have hd : Incidences z := fun i => ⟨(anchor_incidence hb hk i).2.1.le,
    (anchor_incidence hb hk i).2.2.le⟩
  obtain ⟨hr,hU⟩ := radius_window hb
  have h₀ : z 29 < 1 := hU.trans (by norm_num [Root.cap])
  have hs : (z 29)^2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr h₀) (show 0 < 1+z 29 by linarith)]
  obtain ⟨h₁,h₂,h₃⟩ := surrounding hb
  apply Geometry.FiniteComplex.FiniteRadialFan.covers_of_fan (by decide : 0 < 17) (anchor z) (center z)
    (fun i => owner (next i)) (z 29) hr.le hs 0 6 12 h₁ h₂ h₃
    (fun i => (anchor_incidence hb hk i).1)
  · exact adjacent_positive hb
  · exact fun i => (hd i).2
  · exact fun i => (hd (next i)).1
  · intro i p hp
    obtain ⟨k,hk'⟩ := fan_filled hb i hp
    exact source_covered hb hk hd k hk'

end DiskCovering.N29.Upper.Mesh
