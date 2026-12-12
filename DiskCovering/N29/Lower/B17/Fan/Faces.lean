module

public import DiskCovering.N29.Lower.B17.Fan.Endpoints
public import DiskCovering.N29.Lower.Classification.OriginalOrientation
meta import DiskCovering.N29.Lower.B17.Fan.Endpoints
meta import DiskCovering.N29.Lower.Classification.OriginalOrientation

@[expose] public section

/-! The original ordered rim orients each boundary SOO. The original ear
and its unique opposite triangle orient the marked clipped jump. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
open DiskCovering.N29.Lower.B17.B17Unit22 (faceSites)
open Geometry.Basic (cross vsmul vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample
open Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiFaceOrientation

private theorem positive_label {n : Nat} (d : Fin n→Point) (a b c x y z : Fin n)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (sx : x=a ∨ x=b ∨ x=c)
    (sy : y=a ∨ y=b ∨ y=c) (sz : z=a ∨ z=b ∨ z=c)
    (positive : 0<orient (d x) (d y) (d z)) (no : (b,a)∉({(x,y),(y,z),(z,x)}:Finset (Fin n × Fin n))) :
    0<orient (d a) (d b) (d c) := by
  rcases sx with rfl|rfl|rfl <;> rcases sy with rfl|rfl|rfl <;> rcases sz with rfl|rfl|rfl <;>
    simp_all [orient,cross,vsub] <;> nlinarith only [positive]

theorem rim_positive {M n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    (L : CappedMinimum M n r d) (freq : Recurs d mark r K) {a b c : Fin n}
    (tri : ({a,b,c}:Finset (Fin n))∈K.1) (edge : (a,b)∈K.2)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : 0<orient (d a) (d b) (d c) := by
  obtain ⟨orientation,pos⟩ := freq.original_orientation L
  let f : ↥K.1 := ⟨_,tri⟩
  let t := orientation.val f
  have E : (a,b)∈Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges Finset.univ (fun f => tripleEdges (orientation.val f)) :=
    by rwa [orientation.property.2.2]
  have unused := (Finset.mem_filter.mp E).2
  have forbidden : (b,a)∉tripleEdges t := fun h => unused (Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,h⟩)
  have vertices : ({t.1,t.2.1,t.2.2}:Finset (Fin n))={a,b,c} := (orientation.property.1 f).1
  have member (u : Fin n) (h : u∈({t.1,t.2.1,t.2.2}:Finset (Fin n))) : u=a ∨ u=b ∨ u=c := by
    rw [vertices] at h;simpa using h
  exact positive_label d a b c t.1 t.2.1 t.2.2 ab ac bc (member _ (by simp)) (member _ (by simp))
    (member _ (by simp)) (pos f) forbidden

theorem orientation_of_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {w : List Int} (good : outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    {j : Nat} (m : j∈1::ordinary) : let p := scaled d label
    0<cross (vsub (p (rowFor w j).b) (p (rowFor w j).a)) (vsub (p (rowFor w j).c) (p (rowFor w j).a)) := by
  let d' (k : Nat) := d (label (site k))
  let v (k : Nat) := label (site k)
  have rim (i : Fin 17) : (v i.val,v ((i.val+1)%17))∈K.2 := by
    rw [←order.2.2];exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have oriented : 0<orient (d' (rowFor w j).b) (d' (rowFor w j).c) (d' (rowFor w j).a) := by
    rcases List.mem_cons.mp m with rfl|ordinaryMem
    · have f : ({v 0,v 1,v 2}:Finset (Fin n))∈K.1 := by
        simpa [v,labelledTriangle,fs,faceSites] using real 0
      have g : ({v 17,v 0,v 2}:Finset (Fin n))∈K.1 := by
        simpa [v,labelledTriangle,fs,faceSites] using real 1
      have pair {a b : Nat} (h : site a≠site b) : v a≠v b := label.injective.ne h
      have ear := rim_positive L freq f (rim 0) (pair (by decide)) (pair (by decide)) (pair (by decide))
      have neq : ({v 0,v 1,v 2}:Finset (Fin n))≠{v 17,v 0,v 2} := by
        intro eq
        have one : v 1∈({v 17,v 0,v 2}:Finset (Fin n)) := eq ▸ (show v 1∈({v 0,v 1,v 2}:Finset (Fin n)) by simp)
        simp only [Finset.mem_insert,Finset.mem_singleton] at one
        rcases one with h|h|h
        · exact (pair (a:=1) (b:=17) (by decide)) h
        · exact (pair (a:=1) (b:=0) (by decide)) h
        · exact (pair (a:=1) (b:=2) (by decide)) h
      have sides := freq.original_opposite L f g neq (i:=v 0) (j:=v 2) (k:=v 1) (l:=v 17)
        (pair (by decide)) (pair (by decide)) (pair (by decide)) (pair (by decide)) (pair (by decide))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      change 0<orient (d (v 0)) (d (v 2)) (d (v 17))
      have flip := orient_swap (d (v 0)) (d (v 1)) (d (v 2))
      change orient (d (v 0)) (d (v 2)) (d (v 1))*orient (d (v 0)) (d (v 2)) (d (v 17))<0 at sides
      rw [flip] at sides
      have signs := (mul_neg_iff.mp sides).resolve_left (fun x => lt_asymm (neg_neg_of_pos ear) x.1)
      exact signs.2
    · have checkedOrd : ∀ k∈ordinary, k<17 ∧ (chord k).1=k ∧ (chord k).2=(k+1)%17 := by native_decide
      obtain ⟨lt,b,c⟩ := checkedOrd j ordinaryMem
      let E := rowFor w j
      obtain ⟨ok,shape⟩ := read_row good (List.mem_cons_of_mem 1 ordinaryMem)
      obtain ⟨jk,_,ab,ac,bc⟩ := of_decide_eq_true ok
      have original := real ⟨j,jk⟩
      rw [shape] at original
      have tri : ({v E.b,v E.c,v E.a}:Finset (Fin n))∈K.1 := by
        have h : ({v E.a,v E.b,v E.c}:Finset (Fin n))∈K.1 := by simpa [labelledTriangle,v,E] using original
        rwa [show ({v E.b,v E.c,v E.a}:Finset (Fin n))={v E.a,v E.b,v E.c} by ext x;simp [or_comm,or_left_comm]]
      have edge : (v E.b,v E.c)∈K.2 := by change (v (chord j).1,v (chord j).2)∈_;rw [b,c];exact rim ⟨j,lt⟩
      exact rim_positive L freq tri edge (label.injective.ne bc) (label.injective.ne ab.symm) (label.injective.ne ac.symm)
  have cyclic := orient_rotate (d' (rowFor w j).a) (d' (rowFor w j).b) (d' (rowFor w j).c)
  rw [cyclic] at oriented
  change 0<cross (vsub (vsmul (Classification.B17Unit22.OrdinaryFoot.q:ℝ) _) (vsmul (Classification.B17Unit22.OrdinaryFoot.q:ℝ) _))
      (vsub (vsmul (Classification.B17Unit22.OrdinaryFoot.q:ℝ) _) (vsmul (Classification.B17Unit22.OrdinaryFoot.q:ℝ) _))
  have sc (x y z : Point) : cross (vsub (vsmul (Classification.B17Unit22.OrdinaryFoot.q:ℝ) y) (vsmul (Classification.B17Unit22.OrdinaryFoot.q:ℝ) x))
      (vsub (vsmul (Classification.B17Unit22.OrdinaryFoot.q:ℝ) z) (vsmul (Classification.B17Unit22.OrdinaryFoot.q:ℝ) x))=(Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*orient x y z := by
    dsimp [vsub,vsmul,cross,orient];ring
  rw [sc];exact mul_pos (by norm_num [Classification.B17Unit22.OrdinaryFoot.q]) oriented

theorem shell_orientation {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    {j : Nat} (m : j∈1::ordinary) : let p := scaled d label
    0<cross (vsub (p (row j).b) (p (row j).a)) (vsub (p (row j).c) (p (row j).a)) :=
  orientation_of_word outerRows_checked L freq order real m

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
