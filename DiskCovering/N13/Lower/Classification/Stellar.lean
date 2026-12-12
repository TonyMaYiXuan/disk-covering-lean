module

public import DiskCovering.N13.Lower.Classification.Geometry

@[expose] public section

namespace DiskCovering.N13.Lower.Classification.Reduction
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length sqNorm)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi

/-- A center face with its original, shared physical point. -/
structure WitnessFace (m : Nat) where
  a : Fin m
  b : Fin m
  c : Fin m
  witness : Point

def WitnessFace.Valid {m : Nat} (x : Fin m → Point) (ρ : ℝ) (f : WitnessFace m) : Prop :=
  sqDist f.witness (x f.a) ≤ ρ^2 ∧ sqDist f.witness (x f.b) ≤ ρ^2 ∧
    sqDist f.witness (x f.c) ≤ ρ^2

structure RodMesh (m b : Nat) (ρ : ℝ) where
  center : Fin m → Point
  boundary : Fin b → Fin m
  injective : Function.Injective boundary
  anchor : Fin b → Point
  next : Fin b → Fin b
  unit : ∀ i, sqNorm (anchor i) = 1
  switches : ∀ i, sqDist (anchor i) (center (boundary i)) ≤ ρ^2 ∧
    sqDist (anchor i) (center (boundary (next i))) ≤ ρ^2
  faces : List (WitnessFace m)
  faceValid : ∀ f ∈ faces, f.Valid center ρ
  faceCount : faces.length + b + 2 = 2*m

def WitnessFace.lift {m : Nat} (f : WitnessFace m) : WitnessFace (m+1) :=
  ⟨f.a.castSucc,f.b.castSucc,f.c.castSucc,f.witness⟩

noncomputable def actualMesh {R : ℝ} (D : RadialStrictVoronoiCover 13 R) :
    RodMesh D.m D.B D.rho := by
  classical
  let enum := (Fintype.equivFin D.Face).symm
  let row (f : D.Face) : WitnessFace D.m :=
    ⟨f.labels 0,f.labels 1,f.labels 2,D.witness f⟩
  refine ⟨D.center,D.boundary.owner,D.owner_injective,D.boundary.switch,D.boundary.next,
    D.boundary.switch_unit,(Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods D.boundary) D.covering,List.ofFn (fun i => row (enum i)),?_,?_⟩
  · intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact ⟨D.witness_rods (enum i) ((enum i).labels_mem 0),
      D.witness_rods (enum i) ((enum i).labels_mem 1),
      D.witness_rods (enum i) ((enum i).labels_mem 2)⟩
  · rw [List.length_ofFn, Fintype.card_coe]
    exact actual_face_count D

def starFaces {m : Nat} (f : WitnessFace m) (rest : List (WitnessFace m)) :
    List (WitnessFace (m+1)) :=
  let v := Fin.last m
  ⟨f.a.castSucc,f.b.castSucc,v,f.witness⟩ ::
  ⟨f.b.castSucc,f.c.castSucc,v,f.witness⟩ ::
  ⟨f.c.castSucc,f.a.castSucc,v,f.witness⟩ :: rest.map WitnessFace.lift

/-- Record the actual incidence replacement, including every face outside the star. -/
structure StellarStep {m b : Nat} {ρ : ℝ} (M : RodMesh m b ρ) (N : RodMesh (m+1) b ρ) : Prop where
  anchors : N.anchor = M.anchor
  successor : N.next = M.next
  oldSites : ∀ i, N.center i.castSucc = M.center i
  boundarySites : ∀ i, N.boundary i = (M.boundary i).castSucc
  replacement : ∃ f fs, M.faces = f :: fs ∧ N.faces = starFaces f fs ∧ N.center (Fin.last m) = M.center f.a

inductive StellarHistory {b : Nat} {ρ : ℝ} {m : Nat} (M : RodMesh m b ρ) :
    {n : Nat} → RodMesh n b ρ → Prop where
  | start : StellarHistory M M
  | step {n : Nat} {P : RodMesh n b ρ} {N : RodMesh (n+1) b ρ} :
      StellarHistory M P → StellarStep P N → StellarHistory M N

/-- A stellar subdivision preserves every physical inequality and the cyclic boundary.
Only the center positions of the old and added vertex may coincide. -/
theorem subdivide {m b : Nat} {ρ : ℝ} (M : RodMesh m b ρ) (hf : M.faces ≠ []) :
    ∃ N : RodMesh (m+1) b ρ, StellarStep M N := by
  cases he : M.faces with
  | nil => exact (hf he).elim
  | cons f fs =>
    let x : Fin (m+1) → Point := Fin.lastCases (M.center f.a) M.center
    let v := Fin.last m
    let t₁ : WitnessFace (m+1) := ⟨f.a.castSucc,f.b.castSucc,v,f.witness⟩
    let t₂ : WitnessFace (m+1) := ⟨f.b.castSucc,f.c.castSucc,v,f.witness⟩
    let t₃ : WitnessFace (m+1) := ⟨f.c.castSucc,f.a.castSucc,v,f.witness⟩
    have old (i : Fin m) : x i.castSucc = M.center i := by simp [x]
    have fresh : x v = M.center f.a := by simp [x,v]
    have valid := M.faceValid f (by simp [he])
    have h1 : t₁.Valid x ρ := by
      simpa only [WitnessFace.Valid,t₁,old,fresh] using And.intro valid.1 ⟨valid.2.1,valid.1⟩
    have h2 : t₂.Valid x ρ := by
      simpa only [WitnessFace.Valid,t₂,old,fresh] using And.intro valid.2.1 ⟨valid.2.2,valid.1⟩
    have h3 : t₃.Valid x ρ := by
      simpa only [WitnessFace.Valid,t₃,old,fresh] using And.intro valid.2.2 ⟨valid.1,valid.1⟩
    refine ⟨⟨x,fun i => (M.boundary i).castSucc,?_,M.anchor,M.next,M.unit,?_,
      t₁::t₂::t₃::fs.map WitnessFace.lift,?_,?_⟩,
      ⟨rfl,rfl,old,fun _ => rfl,⟨f,fs,he,rfl,fresh⟩⟩⟩
    · intro i j hij
      exact M.injective (Fin.castSucc_injective _ hij)
    · intro i
      simpa only [old] using M.switches i
    · intro g hg
      simp only [List.mem_cons,List.mem_map] at hg
      rcases hg with rfl | rfl | rfl | ⟨s,hs,rfl⟩
      · exact h1
      · exact h2
      · exact h3
      · simpa only [WitnessFace.Valid,WitnessFace.lift,old] using
          M.faceValid s (by simp [he,hs])
    · have H := M.faceCount
      rw [he,List.length_cons] at H
      simp only [List.length_cons,List.length_map]
      omega

theorem pad_to {m b : Nat} {ρ : ℝ} (M : RodMesh m b ρ) (hb : 3 ≤ b) (hi : b < m)
    (k : Nat) : ∃ N : RodMesh (m+k) b ρ, N.anchor = M.anchor ∧ N.next = M.next ∧ StellarHistory M N := by
  induction k with
  | zero => exact ⟨M,rfl,rfl,.start⟩
  | succ k ih =>
    obtain ⟨N,ha,hn,history⟩ := ih
    have hf : N.faces ≠ [] := by
      intro he
      have hc := N.faceCount
      rw [he,List.length_nil] at hc
      omega
    obtain ⟨N',step⟩ := subdivide N hf
    exact ⟨N',step.anchors.trans ha,step.successor.trans hn,.step history step⟩

/-- The thirteen abstract center labels, their face count, and all shared rods
are available even when irredundant restriction deleted sites. -/
theorem thirteen_site_realization {centers : Fin 13 → Point} {r : ℝ}
    (hc : covers 13 centers r) (hr : r < radius) :
    ∃ (D : RadialStrictVoronoiCover 13 radius) (N : RodMesh 13 D.B D.rho),
      r < D.rho ∧ (D.B = 9 ∨ D.B = 10 ∨ D.B = 11 ∨ D.B = 12) ∧
      N.anchor = D.boundary.switch ∧ N.next = D.boundary.next ∧
      N.faces.length = 24-D.B ∧ StellarHistory (actualMesh D) N := by
  obtain ⟨D,hsmall,hfam,_⟩ := actual_families hc hr
  have hb : 3 ≤ D.B := by omega
  obtain ⟨N,ha,hn,history⟩ := pad_to (actualMesh D) hb D.boundary_count_lt_sites (13-D.m)
  have finish (k : Nat) (T : RodMesh k D.B D.rho) (hk : k = 13)
      (h₁ : T.anchor = D.boundary.switch) (h₂ : T.next = D.boundary.next)
      (ht : StellarHistory (actualMesh D) T) :
      ∃ U : RodMesh 13 D.B D.rho, r < D.rho ∧
        (D.B = 9 ∨ D.B = 10 ∨ D.B = 11 ∨ D.B = 12) ∧
        U.anchor = D.boundary.switch ∧ U.next = D.boundary.next ∧
        U.faces.length = 24-D.B ∧ StellarHistory (actualMesh D) U := by
    subst k
    have hcount := T.faceCount
    exact ⟨T,hsmall,hfam,h₁,h₂,by omega,ht⟩
  exact ⟨D,finish _ N (Nat.add_sub_of_le D.within_budget) ha hn history⟩

end DiskCovering.N13.Lower.Classification.Reduction
