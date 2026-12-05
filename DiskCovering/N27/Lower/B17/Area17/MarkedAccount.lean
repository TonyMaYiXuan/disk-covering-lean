module

public import DiskCovering.N27.Lower.B17.Area17.MarkedFan

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open PhaseClosure MarkedTriangle
open scoped BigOperators

def positiveSectors (w : List Nat) :=
  (List.range w.length).filter (fun j => decide (0<w.getD j 0))

def ownerRim : List Arm :=
  (List.finRange 17).map (fun i => (.owner i,.owner (successor i)))

def oiiEdges (w : List Nat) (j : Nat) : List Arm :=
  let a := Port.shell ((j+1)%w.length)
  let b := Port.shell j
  let c := Port.owner (oi (w.take j).sum)
  [(a,b),(b,c),(c,a)]

def outerEdges (w : List Nat) := (positiveSectors w).flatMap (sectorBoundary w)
def middleEdges (w : List Nat) := (List.range w.length).flatMap (oiiEdges w)

def Account (w : List Nat) : Prop :=
  let all := rim w.length ++ outerEdges w ++ middleEdges w ++ ownerRim.map Prod.swap
  all.Perm (all.map Prod.swap) ∧
  ((positiveSectors w).flatMap (ownerChain w)).Perm ownerRim ∧
  ((positiveSectors w).map (fun j => w.getD j 0)).sum=17

instance (w : List Nat) : Decidable (Account w) := by
  unfold Account
  infer_instance

theorem area_append (a b : List Arm) (z : Port → Point) :
    area (a++b) z=area a z+area b z := by simp [area]

theorem area_swap (g : List Arm) (z : Port → Point) :
    area (g.map Prod.swap) z= -area g z := by
  induction g with
  | nil => simp [area]
  | cons a g ih =>
    change cross (z a.2) (z a.1) + area (g.map Prod.swap) z = -(cross (z a.1) (z a.2)+area g z)
    rw [ih]
    dsimp [cross]
    ring

private theorem distance_flat {α : Type} (g : List α) (f : α → List Arm) (z : Port → Point) :
    distances (g.flatMap f) z = (g.map (fun t => distances (f t) z)).sum := by
  induction g with
  | nil => simp [distances]
  | cons a g ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
    rw [←ih]
    simp only [distances,List.map_append,List.sum_append]

private theorem area_flat {α : Type} (g : List α) (f : α → List Arm) (z : Port → Point) :
    area (g.flatMap f) z = (g.map (fun t => area (f t) z)).sum := by
  induction g with
  | nil => simp [area]
  | cons a g ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,←ih,area_append]

theorem account_area {w : List Nat} (hw : Account w) (z : Port → Point) :
    area (middleEdges w) z = area ownerRim z-area (rim w.length) z-area (outerEdges w) z := by
  let g := rim w.length ++ outerEdges w ++ middleEdges w ++ ownerRim.map Prod.swap
  have h : area g z=area (g.map Prod.swap) z :=
    (hw.1.map (fun e : Arm => cross (z e.1) (z e.2))).sum_eq
  rw [area_swap] at h
  simp only [g,area_append,area_swap] at h
  linarith only [h]

private theorem sum_prices {α : Type} (L : List α) (a d : α → ℝ) (n : α → Nat)
    (b c r : ℝ) (h : ∀ j∈L, a j/2-b/4*d j≤(n j : ℝ)*c*r^2) :
    (L.map a).sum/2-b/4*(L.map d).sum ≤ ((L.map n).sum : ℝ)*c*r^2 := by
  induction L with
  | nil => simp
  | cons v t ih =>
    have hv := h v (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    linarith only [ht,hv]

theorem marked_outer {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (p : Price) (hw : Account P.word) :
    area (outerEdges P.word) (point P hc)/2 -
    coeff p/4*distances ownerRim (point P hc) ≤ 17*intercept p*C.coveringRadius^2 := by
  let z := point P hc
  let w := P.word
  let L := positiveSectors w
  have each (j) (hj : j∈L) :
      area (sectorBoundary w j) z/2 - coeff p/4*distances (ownerChain w j) z ≤
      (w.getD j 0 : ℝ)*intercept p*C.coveringRadius^2 := by
    have hit := List.mem_filter.mp hj
    exact original_fan_marks P hc j (List.mem_range.mp hit.1) (of_decide_eq_true hit.2) p
  have bound := sum_prices L (fun j => area (sectorBoundary w j) z)
    (fun j => distances (ownerChain w j) z) (fun j => w.getD j 0)
    (coeff p) (intercept p) C.coveringRadius each
  have hd : distances (L.flatMap (ownerChain w)) z=distances ownerRim z :=
    (hw.2.1.map (fun e : Arm => sqDist (z e.1) (z e.2))).sum_eq
  rw [←area_flat,←distance_flat,hd,hw.2.2] at bound
  exact bound

theorem marked_middle {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (p : Price) (hw : Account P.word) :
    (area ownerRim (point P hc)-area (rim P.word.length) (point P hc)-area (outerEdges P.word) (point P hc))/2 -
      coeff p/4*distances (rim P.word.length) (point P hc) ≤
      P.word.length*intercept p*C.coveringRadius^2 := by
  let w := P.word
  let z := point P hc
  let d (j : Nat) := sqDist (z (.shell j)) (z (.shell ((j+1)%w.length)))
  have o := original P hc
  have each (j) (hj : j∈List.range w.length) :
      area (oiiEdges w j) z/2 - coeff p/4*d j ≤ ((1 : Nat):ℝ)*intercept p*C.coveringRadius^2 := by
    let g : List Arm := [(.witness j,.shell j),(.witness j,.shell ((j+1)%w.length)),
      (.witness j,.owner (oi (w.take j).sum))]
    have hg : g∈groups w := List.mem_append_right _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
    have h := triangle p
      (o.arm g hg (.witness j,.shell ((j+1)%w.length)) (by simp [g]))
      (o.arm g hg (.witness j,.shell j) (by simp [g]))
      (o.arm g hg (.witness j,.owner (oi (w.take j).sum)) (by simp [g]))
      true false false (by decide)
    simp only [weight,ite_true,ite_false,Bool.false_eq_true,zero_mul,one_mul,add_zero] at h
    convert h using 1 <;> simp [oiiEdges,area,d,orient,cross,vsub,sqDist]
    ring
  have bound := sum_prices (List.range w.length) (fun j => area (oiiEdges w j) z) d (fun _ => 1)
    (coeff p) (intercept p) C.coveringRadius each
  rw [←area_flat] at bound
  have hn (k : Nat) : ((List.range k).map (fun _ => (1:Nat))).sum=k := by
    simp only [List.map_const',List.length_range,List.sum_replicate_nat,Nat.mul_one]
  rw [hn] at bound
  rw [←account_area hw]
  simpa only [middleEdges,distances,rim,List.map_map,Function.comp_def,d,z,w] using bound

end DiskCovering.N27.Classification.Area17
