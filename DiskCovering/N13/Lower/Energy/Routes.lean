module

public import DiskCovering.N13.Lower.Energy.CandidateTransport
public import DiskCovering.N13.Lower.Energy.Families

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric

open Residual.Forest

def route (p : Nat × Nat) (t : Tree) : Bool :=
  let fs := decodedFaces p.1 p.2
  if t.residual = 1138 then
    decide (p.1 = 10 ∧ t.boundary = 10) && candidateCheck fs t.faces
  else decide (p.1 = t.boundary ∧ fs = t.faces)

def routeAll : List (Nat × Nat) → List Tree → Bool
  | [], [] => true
  | p::ps, t::ts => route p t && routeAll ps ts
  | _, _ => false

def checkRoutes : Bool :=
  match Exact.Certificate.CompactStream.parse treeCode (Exact.Certificate.CompactStream.readList readTree) with
  | none => false
  | some ts => routeAll residualList (ts.mergeSort (fun a b => a.residual ≤ b.residual))

theorem routeAll_member {ps : List (Nat × Nat)} {ts : List Tree} {p : Nat × Nat}
    (h : routeAll ps ts = true) (hp : p ∈ ps) : ∃ t ∈ ts, route p t = true := by
  induction ps generalizing ts with
  | nil => simp at hp
  | cons x xs ih =>
    cases ts with
    | nil => simp [routeAll] at h
    | cons t ts =>
      obtain ⟨hx,hs⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hp with rfl | hm
      · exact ⟨t,List.mem_cons_self,hx⟩
      · obtain ⟨q,hq,hroute⟩ := ih hs hm
        exact ⟨q,List.mem_cons_of_mem _ hq,hroute⟩

theorem exclude_routed {p : Nat × Nat} {t : Tree} {ts : List Tree}
    (hd : Exact.Certificate.CompactStream.parse treeCode (Exact.Certificate.CompactStream.readList readTree) = some ts)
    (ht : t ∈ ts) (h : route p t = true)
    (P : Physical p.1 (decodedFaces p.1 p.2)) (hs : P.rho < radius) : False := by
  unfold route at h
  dsimp only at h
  split at h
  · obtain ⟨hb,hmap⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true hb
    have conv : ∀ (b : Nat) (fs : List Triple) (τ : Physical b fs),
        b = 10 → t.boundary = 10 → candidateCheck fs t.faces = true → τ.rho < radius → False := by
      intro b fs τ hb₁ hb₂ hm hτ
      subst b
      let q := fromRepresentative τ hm
      have applyTree : ∀ (a : Nat) (ha : a = t.boundary)
          (U : Physical a t.faces), U.rho < radius → False := by
        intro a ha U hU
        subst a
        exact tree_impossible hd ht forest_geometry_checked U hU
      exact applyTree 10 hb₂.symm q hτ
    exact conv _ _ P h₁ h₂ hmap hs
  · obtain ⟨hb,hf⟩ := of_decide_eq_true h
    have conv : ∀ (b : Nat) (fs : List Triple) (U : Physical b fs),
        b = t.boundary → fs = t.faces → U.rho < radius → False := by
      intro b fs U hb' hf' hu
      subst b
      subst fs
      exact tree_impossible hd ht forest_geometry_checked U hu
    exact conv _ _ P hb hf hs

theorem exclude_residual (hc : checkRoutes = true) {p : Nat × Nat} (hp : p ∈ residualList)
    (P : Physical p.1 (decodedFaces p.1 p.2)) (hs : P.rho < radius) : False := by
  unfold checkRoutes at hc
  cases hd : Exact.Certificate.CompactStream.parse treeCode (Exact.Certificate.CompactStream.readList readTree) with
  | none => simp [hd] at hc
  | some ts =>
    rw [hd] at hc
    obtain ⟨t,ht,he⟩ := routeAll_member hc hp
    have hm := (List.mergeSort_perm ts (fun a b => a.residual ≤ b.residual)).mem_iff.mp ht
    exact exclude_routed hd hm he P hs

theorem residual_contains {b : Nat} {rows : List DiskCovering.N13.Lower.Combinatorics.Orbit.Representative} {r : DiskCovering.N13.Lower.Combinatorics.Orbit.Representative}
    (hr : r ∈ rows) (hk : r.kind = 2) : (b,r.faces) ∈ residual b rows := by
  apply List.mem_map.mpr
  exact ⟨r,List.mem_filter.mpr ⟨hr,by simp [hk]⟩,rfl⟩

end DiskCovering.N13.Lower.Energy.Metric
