module

public import DiskCovering.N24.Lower.B14.AnnularLabels

@[expose] public section

namespace DiskCovering.N24.Lower.B14.NoAttachment
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.N24.Lower.B14.OwnerFan
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N24.Lower.B14.Footprint
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

def vertex (s : Fin C.rim.size) (a : ℕ) :=
  run D (guard D C (previous C.rim s)) a

def ActualStep (s : Fin C.rim.size) (a b : ℕ) : Prop :=
  ∃ f : VoronoiFace D.center,f.val={C.rim.vertex s,D.boundary.owner (vertex D C s a),
    D.boundary.owner (vertex D C s b)}

private theorem advance {b x y : Fin D.B} (hb : D.B=14) (hx : forward b x≤3) (hy : forward b y≤3)
    (s : D.boundary.next x=y ∨ D.boundary.next (D.boundary.next x)=y) :
    (D.boundary.next x=y ∧ forward b y=forward b x+1) ∨
    (D.boundary.next (D.boundary.next x)=y ∧ forward b y=forward b x+2) := by
  have i : x.val<14 := hb ▸ x.isLt
  have j : y.val<14 := hb ▸ y.isLt
  have k : b.val<14 := hb ▸ b.isLt
  have nxt (a : Fin D.B) : (D.boundary.next a).val=(a.val+1)%14 := by change _%D.B=_; simp only [hb]
  rcases s with one|two
  · left
    refine ⟨one,?_⟩
    have eq := congrArg Fin.val one
    simp only [nxt] at eq
    dsimp [forward] at hx hy ⊢; simp only [hb] at hx hy ⊢; split_ifs at * <;> omega
  · right
    refine ⟨two,?_⟩
    have eq := congrArg Fin.val two
    simp only [nxt] at eq
    dsimp [forward] at hx hy ⊢; simp only [hb] at hx hy ⊢; split_ifs at * <;> omega

private theorem run_distance (x y : Fin D.B) : run D x (forward x y)=y := by
  apply Fin.ext
  rw [run,finRotate_iterate_val]
  dsimp only [forward]
  split_ifs with h
  · rw [show x.val+(y.val-x.val)=y.val by omega,Nat.mod_eq_of_lt y.isLt]
  · rw [show x.val+(D.B-x.val+y.val)=D.B+y.val by have:=x.isLt; omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt y.isLt]

private theorem linear_difference (hb : D.B=14) {b x y : Fin D.B}
    (px : forward b x≤3) (_py : forward b y≤3) (ord : forward b x≤forward b y) :
    forward x y=forward b y-forward b x := by
  have i : x.val<14 := hb ▸ x.isLt
  have j : y.val<14 := hb ▸ y.isLt
  have k : b.val<14 := hb ▸ b.isLt
  dsimp only [forward] at px _py ord ⊢
  simp only [hb] at px _py ord ⊢
  split_ifs at * <;> omega

/-- A unit step of the numerical word lies either on one true SOO triangle
or on one of the two parts skipped by its genuine, uniquely oriented ear. -/
theorem all_edges_of_ordered (hb : D.B=14) (s : Fin C.rim.size)
    (o : Fin ((star D C s).length-2) → Fin D.B)
    (labels : ∀ j,D.boundary.owner (o j)=(star D C s).vertex (midIndex D C s j))
    (ord : OrderedFan D C s o) {v : ℕ} (hv : v<span D C s) :
    ActualStep D C s v (v+1) ∨
      (v+2≤span D C s ∧ ActualStep D C s v (v+2) ∧ Ear D (vertex D C s v)) ∨
      (0<v ∧ ActualStep D C s (v-1) (v+1) ∧ Ear D (vertex D C s (v-1))) := by
  let P := star D C s
  let n := P.length-2
  have non : 0<n := by have := (end_supports D C s).1; dsimp [n,P]; omega
  let z : Fin n := ⟨0,non⟩
  let l : Fin n := ⟨n-1,by omega⟩
  obtain ⟨b,windows,strict,steps,first,last⟩ := ord
  let h (i : Fin n) := forward b (o i)
  let pos (i : Fin n) := h i-h z
  have start : o z=guard D C (previous C.rim s) := first z rfl
  have stop : o l=guard D C s := last l (by change n-1+1=n; omega)
  have floor (i : Fin n) : h z≤h i := strict.monotone (by change 0≤_; omega)
  have suffix (i : Fin n) : pos i≤pos l := Nat.sub_le_sub_right
    (strict.monotone (show i≤l by change i.val≤n-1; have:=i.isLt; omega)) _
  have p (i : Fin n) : pos i=forward (o z) (o i) :=
    (linear_difference D hb (windows z) (windows i) (floor i)).symm
  have top : pos l=span D C s := by rw [p,start,stop]; rfl
  have identify (i : Fin n) : o i=vertex D C s (pos i) := by
    rw [vertex,p,←start,run_distance]
  let A : Finset (Fin n) := Finset.univ.filter (fun i=>pos i≤v)
  have zero : z∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [pos]; omega⟩
  let i := A.max' ⟨z,zero⟩
  have im : i∈A := Finset.max'_mem _ _
  have pi : pos i≤v := (Finset.mem_filter.mp im).2
  have below : i.val + 1 < n := by
    by_contra! ge
    have eq : i=l := Fin.ext (by change i.val=n-1; have := i.isLt; omega)
    rw [eq,top] at pi
    omega
  let j : Fin n := ⟨i.val+1,below⟩
  have pj : v<pos j := by
    by_contra! le
    have max := Finset.le_max' A j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩)
    change i.val + 1 ≤ i.val at max; omega
  have step := steps i j rfl
  have diff := advance D hb (windows i) (windows j) (step.imp id And.left)
  let edge : Fin (P.length-1) := ⟨i.val+1,by have:=j.isLt; dsimp [j,n] at this; omega⟩
  have H := P.face_vertices edge
  have p₀ : P.vertex ⟨edge.val,by have:=edge.isLt; omega⟩=D.boundary.owner (vertex D C s (pos i)) := by
    rw [←identify i]; exact (labels i).symm
  have p₁ : P.vertex ⟨edge.val+1,by have:=edge.isLt; omega⟩=D.boundary.owner (vertex D C s (pos j)) := by
    rw [←identify j]; exact (labels j).symm
  have face : ActualStep D C s (pos i) (pos j) := ⟨P.face edge,by rwa [p₀,p₁] at H⟩
  rcases diff with ⟨one,dist⟩|⟨two,dist⟩
  · change h j=h i+1 at dist
    have fi := floor i
    have a : pos i=v := by dsimp [pos] at pi pj ⊢; omega
    have b : pos j=v+1 := by dsimp [pos] at a ⊢; omega
    exact Or.inl (by simpa only [a,b] using face)
  · change h j=h i+2 at dist
    have e : Ear D (o i) := by
      rcases step with a|b
      · have ne (k : Fin D.B) : D.boundary.next k≠k := D.boundary.next_ne_self (by change 2≤D.B; omega) _
        exact False.elim (ne (D.boundary.next (o i)) (two.trans a.symm))
      · exact b.2
    rw [identify i] at e
    have fi := floor i
    have bound := suffix j
    rw [top] at bound
    by_cases a : pos i=v
    · have b : pos j=v+2 := by dsimp [pos] at a ⊢; omega
      exact Or.inr (Or.inl ⟨b ▸ bound, by simpa only [a,b] using face, a ▸ e⟩)
    · have z0 : 0<v := by omega
      have a' : pos i=v-1 := by dsimp [pos] at pi pj a ⊢; omega
      have b : pos j=v+1 := by dsimp [pos] at a' ⊢; omega
      exact Or.inr (Or.inr ⟨z0, by simpa only [a',b] using face, a' ▸ e⟩)

theorem all_edges (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    (s : Fin C.rim.size) {v : ℕ} (hv : v<span D C s) :
    ActualStep D C s v (v+1) ∨
      (v+2≤span D C s ∧ ActualStep D C s v (v+2) ∧ Ear D (vertex D C s v)) ∨
      (0<v ∧ ActualStep D C s (v-1) (v+1) ∧ Ear D (vertex D C s (v-1))) :=
  all_edges_of_ordered D C hb s _ (ownerAt_label D C s ha) (increasing_fan D hR hb C s ha) hv

end
end DiskCovering.N24.Lower.B14.NoAttachment
