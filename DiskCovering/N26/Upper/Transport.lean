module

public import DiskCovering.N26.Upper.Quarter
public import DiskCovering.N26.Upper.Orientation

@[expose] public section

namespace DiskCovering.N26.Upper
open DiskCovering.N26.Root (reflectX reflectY antipode centersAt anchorsAt)
open Geometry.Basic (sqNorm)
open Geometry.Rod.MeshCertificate Exact.Interval
noncomputable section

def act : Fin 4 → Point → Point := ![id,reflectX,reflectY,antipode]

def horizontalImpl : Fin 26 → Fin 26 := (fun k => match k.val with
  | 0 => 0
  | 1 => 15
  | 2 => 14
  | 3 => 13
  | 4 => 12
  | 5 => 11
  | 6 => 10
  | 7 => 9
  | 8 => 8
  | 9 => 7
  | 10 => 6
  | 11 => 5
  | 12 => 4
  | 13 => 3
  | 14 => 2
  | 15 => 1
  | 16 => 16
  | 17 => 23
  | 18 => 22
  | 19 => 21
  | 20 => 20
  | 21 => 19
  | 22 => 18
  | 23 => 17
  | 24 => 24
  | _ => 25)
@[simp] theorem horizontalImpl_0 : horizontalImpl 0 = 0 := rfl
@[simp] theorem horizontalImpl_1 : horizontalImpl 1 = 15 := rfl
@[simp] theorem horizontalImpl_2 : horizontalImpl 2 = 14 := rfl
@[simp] theorem horizontalImpl_3 : horizontalImpl 3 = 13 := rfl
@[simp] theorem horizontalImpl_4 : horizontalImpl 4 = 12 := rfl
@[simp] theorem horizontalImpl_5 : horizontalImpl 5 = 11 := rfl
@[simp] theorem horizontalImpl_6 : horizontalImpl 6 = 10 := rfl
@[simp] theorem horizontalImpl_7 : horizontalImpl 7 = 9 := rfl
@[simp] theorem horizontalImpl_8 : horizontalImpl 8 = 8 := rfl
@[simp] theorem horizontalImpl_9 : horizontalImpl 9 = 7 := rfl
@[simp] theorem horizontalImpl_10 : horizontalImpl 10 = 6 := rfl
@[simp] theorem horizontalImpl_11 : horizontalImpl 11 = 5 := rfl
@[simp] theorem horizontalImpl_12 : horizontalImpl 12 = 4 := rfl
@[simp] theorem horizontalImpl_13 : horizontalImpl 13 = 3 := rfl
@[simp] theorem horizontalImpl_14 : horizontalImpl 14 = 2 := rfl
@[simp] theorem horizontalImpl_15 : horizontalImpl 15 = 1 := rfl
@[simp] theorem horizontalImpl_16 : horizontalImpl 16 = 16 := rfl
@[simp] theorem horizontalImpl_17 : horizontalImpl 17 = 23 := rfl
@[simp] theorem horizontalImpl_18 : horizontalImpl 18 = 22 := rfl
@[simp] theorem horizontalImpl_19 : horizontalImpl 19 = 21 := rfl
@[simp] theorem horizontalImpl_20 : horizontalImpl 20 = 20 := rfl
@[simp] theorem horizontalImpl_21 : horizontalImpl 21 = 19 := rfl
@[simp] theorem horizontalImpl_22 : horizontalImpl 22 = 18 := rfl
@[simp] theorem horizontalImpl_23 : horizontalImpl 23 = 17 := rfl
@[simp] theorem horizontalImpl_24 : horizontalImpl 24 = 24 := rfl
@[simp] theorem horizontalImpl_25 : horizontalImpl 25 = 25 := rfl
def horizontal : Fin 26 → Fin 26 := horizontalImpl
def verticalImpl : Fin 26 → Fin 26 := (fun k => match k.val with
  | 0 => 8
  | 1 => 7
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 3
  | 6 => 2
  | 7 => 1
  | 8 => 0
  | 9 => 15
  | 10 => 14
  | 11 => 13
  | 12 => 12
  | 13 => 11
  | 14 => 10
  | 15 => 9
  | 16 => 20
  | 17 => 19
  | 18 => 18
  | 19 => 17
  | 20 => 16
  | 21 => 23
  | 22 => 22
  | 23 => 21
  | 24 => 25
  | _ => 24)
@[simp] theorem verticalImpl_0 : verticalImpl 0 = 8 := rfl
@[simp] theorem verticalImpl_1 : verticalImpl 1 = 7 := rfl
@[simp] theorem verticalImpl_2 : verticalImpl 2 = 6 := rfl
@[simp] theorem verticalImpl_3 : verticalImpl 3 = 5 := rfl
@[simp] theorem verticalImpl_4 : verticalImpl 4 = 4 := rfl
@[simp] theorem verticalImpl_5 : verticalImpl 5 = 3 := rfl
@[simp] theorem verticalImpl_6 : verticalImpl 6 = 2 := rfl
@[simp] theorem verticalImpl_7 : verticalImpl 7 = 1 := rfl
@[simp] theorem verticalImpl_8 : verticalImpl 8 = 0 := rfl
@[simp] theorem verticalImpl_9 : verticalImpl 9 = 15 := rfl
@[simp] theorem verticalImpl_10 : verticalImpl 10 = 14 := rfl
@[simp] theorem verticalImpl_11 : verticalImpl 11 = 13 := rfl
@[simp] theorem verticalImpl_12 : verticalImpl 12 = 12 := rfl
@[simp] theorem verticalImpl_13 : verticalImpl 13 = 11 := rfl
@[simp] theorem verticalImpl_14 : verticalImpl 14 = 10 := rfl
@[simp] theorem verticalImpl_15 : verticalImpl 15 = 9 := rfl
@[simp] theorem verticalImpl_16 : verticalImpl 16 = 20 := rfl
@[simp] theorem verticalImpl_17 : verticalImpl 17 = 19 := rfl
@[simp] theorem verticalImpl_18 : verticalImpl 18 = 18 := rfl
@[simp] theorem verticalImpl_19 : verticalImpl 19 = 17 := rfl
@[simp] theorem verticalImpl_20 : verticalImpl 20 = 16 := rfl
@[simp] theorem verticalImpl_21 : verticalImpl 21 = 23 := rfl
@[simp] theorem verticalImpl_22 : verticalImpl 22 = 22 := rfl
@[simp] theorem verticalImpl_23 : verticalImpl 23 = 21 := rfl
@[simp] theorem verticalImpl_24 : verticalImpl 24 = 25 := rfl
@[simp] theorem verticalImpl_25 : verticalImpl 25 = 24 := rfl
def vertical : Fin 26 → Fin 26 := verticalImpl
def perm : Fin 4 → Fin 26 → Fin 26 := ![id,horizontal,vertical,fun i => horizontal (vertical i)]
def anchorPerm (g : Fin 4) (i : Fin 16) : Fin 16 :=
  (![i,⟨15-i.val,by omega⟩,⟨(23-i.val)%16, Nat.mod_lt _ (by decide)⟩,
    ⟨(i.val+8)%16,Nat.mod_lt _ (by decide)⟩] : Fin 4 → Fin 16) g

theorem act_dist (g : Fin 4) (a b : Point) : sqDist (act g a) (act g b) = sqDist a b := by
  fin_cases g
  · rfl
  · exact (reflect_dist a b).1
  · exact (reflect_dist a b).2.1
  · exact (reflect_dist a b).2.2

theorem act_norm (g : Fin 4) (a : Point) : sqNorm (act g a) = sqNorm a := by
  fin_cases g <;> simp [act,sqNorm,reflectX,reflectY,antipode]

set_option maxHeartbeats 2000000 in
theorem perm_center (z : Root.Variables) (g : Fin 4) (i : Fin 26) :
    centersAt z (perm g i) = act g (centersAt z i) := by
  have c0 : (Root.quarter z).c0.2 = 0 := rfl
  have c4 : (Root.quarter z).c4.1 = 0 := rfl
  have c16 : (Root.quarter z).c16.2 = 0 := rfl
  have c18 : (Root.quarter z).c18.1 = 0 := rfl
  have c24 : (Root.quarter z).c24.2 = 0 := rfl
  fin_cases g <;> fin_cases i <;> apply Prod.ext <;>
    simp [act,perm,horizontal,vertical,centersAt,reflectX,reflectY,antipode,c0,c4,c16,c18,c24]

set_option maxHeartbeats 1000000 in
theorem perm_anchor (z : Root.Variables) (g : Fin 4) (i : Fin 16) :
    anchorsAt z (anchorPerm g i) = act g (anchorsAt z i) := by
  fin_cases g <;> fin_cases i <;> apply Prod.ext <;>
    simp [act,anchorPerm,anchorsAt,reflectX,reflectY,antipode]

/-- Nine representative center faces. The final face has strict slack. -/
def seed : Fin 9 → List (Fin 26) :=
  ![[1,2,17],[1,16,17],[3,4,18],[3,17,18],[17,18,24],[0,1,16],[16,17,24],[18,24,25],[2,3,17]]

def seedWitness (z : Root.Variables) : Fin 9 → Point :=
  let q := Root.quarter z
  ![q.w1,top1 z,circum q.c3 q.c4 q.c18,q.w3,top2 z,dropR q.c1 (z 2),
    dropR q.c17 (z 2),dropR q.c18 (z 2),(417/1000,568/1000)]

def slackBound (i : Fin 26) : Bounds :=
  let dx := subBounds (pointBounds (417/1000)) (vertexBounds i.val).1
  let dy := subBounds (pointBounds (568/1000)) (vertexBounds i.val).2
  addBounds (mulBounds dx dx) (mulBounds dy dy)

theorem slack_rod (z : Root.Variables) (hz : z ∈ Root.box) (i : Fin 26)
    (h : (slackBound i).hi ≤ (ib 100000 5508 5509).lo) :
    sqDist (seedWitness z 8) (centersAt z i) ≤ z 2 := by
  obtain ⟨hx,hy⟩ := (enclose z hz).2 i.val
  rw [vertex_center] at hx hy
  have dx := subBounds_contains (pointBounds_contains (417/1000)) hx
  have dy := subBounds_contains (pointBounds_contains (568/1000)) hy
  have bd := addBounds_contains (mulBounds_contains dx dx) (mulBounds_contains dy dy)
  have d : sqDist (seedWitness z 8) (centersAt z i) ≤ ((slackBound i).hi : ℝ) := by
    simpa [sqDist,seedWitness,pow_two,slackBound] using bd.2
  have tab := (enclose z hz).1.t
  exact d.trans ((show ((slackBound i).hi : ℝ) ≤ ((ib 100000 5508 5509).lo : ℝ) by
    exact_mod_cast h).trans tab.1)

private theorem triple_rod (z : Root.Variables) (w : Point) {a b c i : Fin 26}
    (h : threeRods w (centersAt z a) (centersAt z b) (centersAt z c) (z 2))
    (hi : i ∈ [a,b,c]) : sqDist w (centersAt z i) ≤ z 2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact h.1.le
  · exact h.2.1.le
  · exact h.2.2.le

theorem seeds_valid (z : Root.Variables) (hz : z ∈ Root.box) (hh : Root.residual z = 0)
    (s : Fin 9) (i : Fin 26) (hi : i ∈ seed s) : sqDist (seedWitness z s) (centersAt z i) ≤ z 2 := by
  have h := (quarter_facts z hz hh).2
  fin_cases s
  · exact triple_rod z _ (a := 1) (b := 2) (c := 17) h.w1217 hi
  · exact triple_rod z _ (a := 1) (b := 16) (c := 17) h.w11617 hi
  · exact triple_rod z _ (a := 3) (b := 4) (c := 18) h.w3418 hi
  · exact triple_rod z _ (a := 3) (b := 17) (c := 18) h.w31718 hi
  · exact triple_rod z _ (a := 17) (b := 18) (c := 24) h.w171824 hi
  · exact triple_rod z _ (a := 0) (b := 1) (c := 16) h.w0116 hi
  · exact triple_rod z _ (a := 16) (b := 17) (c := 24) h.w161724 hi
  · exact triple_rod z _ (a := 18) (b := 24) (c := 25) h.w182425 hi
  · apply slack_rod z hz i
    change i ∈ [2,3,17] at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> decide +kernel

private theorem triple_exact (z : Root.Variables) (w : Point) {a b c i : Fin 26}
    (h : threeRods w (centersAt z a) (centersAt z b) (centersAt z c) (z 2))
    (hi : i ∈ [a,b,c]) : sqDist w (centersAt z i) = z 2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem seed_tight (z : Root.Variables) (hz : z ∈ Root.box) (hh : Root.residual z = 0)
    (s : Fin 9) (hs : s.val < 8) (i : Fin 26) (hi : i ∈ seed s) : sqDist (seedWitness z s) (centersAt z i) = z 2 := by
  have h := (quarter_facts z hz hh).2
  fin_cases s
  · exact triple_exact z _ (a := 1) (b := 2) (c := 17) h.w1217 hi
  · exact triple_exact z _ (a := 1) (b := 16) (c := 17) h.w11617 hi
  · exact triple_exact z _ (a := 3) (b := 4) (c := 18) h.w3418 hi
  · exact triple_exact z _ (a := 3) (b := 17) (c := 18) h.w31718 hi
  · exact triple_exact z _ (a := 17) (b := 18) (c := 24) h.w171824 hi
  · exact triple_exact z _ (a := 0) (b := 1) (c := 16) h.w0116 hi
  · exact triple_exact z _ (a := 16) (b := 17) (c := 24) h.w161724 hi
  · exact triple_exact z _ (a := 18) (b := 24) (c := 25) h.w182425 hi
  · exact ((by decide : ¬ (8 : ℕ) < 8) hs).elim

abbrev Route := Fin 9 × Fin 4
def routes : List Route :=
  (List.finRange 9).flatMap fun s => (List.finRange 4).map fun g => (s,g)
def Route.vertices (r : Route) : List (Fin 26) := (seed r.1).map (perm r.2)
def matchFace (r : Route) (i j k : Fin 26) : Bool :=
  (r.vertices.contains i && r.vertices.contains j) && r.vertices.contains k

def facesRouted : Bool := patches.all fun p => match p with
  | .inner i j k => routes.any (fun r => matchFace r i j k)
  | _ => true

set_option maxRecDepth 4096 in
theorem routed : facesRouted = true := by decide +kernel

theorem inner_witness (z : Root.Variables) (hz : z ∈ Root.box) (hh : Root.residual z = 0)
    (i j k : Fin 26) (h : Patch.inner i j k ∈ patches) :
    InnerWitness z (Real.sqrt (z 2)) i j k := by
  have hroute : routes.any (fun r => matchFace r i j k) = true :=
    List.all_eq_true.mp routed _ h
  obtain ⟨r,_,hs⟩ := List.any_eq_true.mp hroute
  rcases (by simpa only [matchFace,Bool.and_eq_true,List.contains_iff_mem] using hs :
      (i ∈ r.vertices ∧ j ∈ r.vertices) ∧ k ∈ r.vertices) with ⟨⟨hi,hj⟩,hk⟩
  have ht := (enclose z hz).1.t.1
  norm_num [ib] at ht
  have r2 : (Real.sqrt (z 2))^2 = z 2 := Real.sq_sqrt (by linarith)
  refine ⟨act r.2 (seedWitness z r.1),?_⟩
  have each (l : Fin 26) (hl : l ∈ r.vertices) :
      sqDist (act r.2 (seedWitness z r.1)) (centersAt z l) ≤ (Real.sqrt (z 2))^2 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    rw [perm_center,act_dist,r2]
    exact seeds_valid z hz hh r.1 a ha
  exact ⟨each i hi,each j hj,each k hk⟩

end
end DiskCovering.N26.Upper
