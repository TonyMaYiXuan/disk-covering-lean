module

public import DiskCovering.N13.Lower.Residual.Forest.Domain
public import DiskCovering.N13.Lower.Residual.Forest.DualExclusion
public import DiskCovering.N13.Lower.Residual.Forest.LocalAnchor

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Forest
open Geometry.Basic (length vsub)

open DiskCovering.Exact.Certificate.CompactStream

def gather {α β : Type*} (read : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: as => do
    let hs ← read a
    let ts ← gather read as
    return hs ++ ts

theorem gather_entry {α β : Type*} {read : α → Option (List β)} {as : List α} {ks : List β}
    (h : gather read as = some ks) {x : α} (hx : x ∈ as) :
    ∃ xs, read x = some xs ∧ ∀ k ∈ xs, k ∈ ks := by
  induction as generalizing ks with
  | nil => simp at hx
  | cons a as ih =>
    cases ha : read a with
    | none => simp [gather,ha] at h
    | some hs =>
      cases ht : gather read as with
      | none => simp [gather,ha,ht] at h
      | some ts =>
        have hk : hs ++ ts = ks := by simpa [gather,ha,ht] using h
        rw [← hk]
        rcases List.mem_cons.mp hx with hax | hrest
        · subst x
          exact ⟨hs,ha,fun k hmem => List.mem_append.mpr (Or.inl hmem)⟩
        · obtain ⟨ls,hr,hm⟩ := ih ht hrest
          exact ⟨ls,hr,fun k hmem => List.mem_append.mpr (Or.inr (hm k hmem))⟩

theorem gather_source {α β : Type*} {read : α → Option (List β)} {as : List α} {ks : List β}
    (h : gather read as = some ks) {k : β} (hk : k ∈ ks) :
    ∃ x ∈ as, ∃ xs, read x = some xs ∧ k ∈ xs := by
  induction as generalizing ks with
  | nil => simp [gather] at h; subst ks; simp at hk
  | cons a as ih =>
    cases ha : read a with
    | none => simp [gather,ha] at h
    | some hs =>
      cases ht : gather read as with
      | none => simp [gather,ha,ht] at h
      | some ts =>
        have he : hs ++ ts = ks := by simpa [gather,ha,ht] using h
        rw [← he] at hk
        rcases List.mem_append.mp hk with hl | hr
        · exact ⟨a,by simp,hs,ha,hl⟩
        · obtain ⟨x,hx,xs,he',hm⟩ := ih ht hr
          exact ⟨x,List.mem_cons_of_mem _ hx,xs,he',hm⟩

def blockKeys (b : Payload × Nat) : Option (List LeafKey) :=
  match parse b.1 (readList readLeaf) with
  | none => none
  | some rows =>
    if rows.length == b.2 && rows.all Leaf.checkRootRanges then some (rows.map Leaf.key) else none

theorem checked_member {b : Payload × Nat} {ks : List LeafKey} {k : LeafKey}
    (hb : checkBlock b.1 b.2 = true) (hs : blockKeys b = some ks) (hk : k ∈ ks) :
    ∃ l, checkLeaf l = true ∧ l.checkRootRanges = true ∧ l.key = k := by
  obtain ⟨rows,hd,_,ha⟩ := checkBlock_sound hb
  simp only [blockKeys,hd] at hs
  split at hs
  next hp =>
    have hn : rows.map Leaf.key = ks := Option.some.inj hs
    rw [← hn] at hk
    obtain ⟨l,hl,hkey⟩ := List.mem_map.mp hk
    exact ⟨l,ha l hl,List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 l hl,hkey⟩
  next => cases hs

theorem select_leaf {ts : List Tree} {bs : List (Payload × Nat)} {ks : List LeafKey}
    (ht : gather Tree.expected ts = some ks) (hs : gather blockKeys bs = some ks)
    (hb : ∀ p ∈ bs, checkBlock p.1 p.2 = true) {t : Tree} (hm : t ∈ ts)
    {x : Nat → ℝ} (hx : t.Feasible x) :
    ∃ l, checkLeaf l = true ∧ l.checkRootRanges = true ∧
      l.key.Belongs t.residual t.boundary t.rods ∧ l.key.Covers x := by
  obtain ⟨ks',ht',hmem⟩ := gather_entry ht hm
  obtain ⟨k,hk,hcase,hx'⟩ := t.expected_covers ht' x hx
  obtain ⟨b,hb',bs',hbKeys,hk'⟩ := gather_source hs (hmem k hk)
  obtain ⟨l,hl,hr,hkey⟩ := checked_member (hb b hb') hbKeys hk'
  exact ⟨l,hl,hr,hkey.symm ▸ hcase,hkey.symm ▸ hx'⟩

theorem selected_dual_impossible {t : Tree} {idx i : Nat} {caps : List CapRow} {rods : List RodRow}
    {x : Nat → ℝ} (z : Nat → Point) (h : checkLeaf (.dual idx i caps rods) = true)
    (hm : (Leaf.dual idx i caps rods).key.Belongs t.residual t.boundary t.rods)
    (hc : (Leaf.dual idx i caps rods).key.Covers x)
    (hzero : z 0 = (1,0))
    (hrod : ∀ e ∈ t.rods, length (vsub (z e.1) (z e.2)) ≤ upperRadius)
    (hanchor : ∀ j, j+1 < t.boundary →
      z (j+1) = (Real.cos (2*Real.pi*x (j+1)/160000), Real.sin (2*Real.pi*x (j+1)/160000))) :
    False := by
  apply checkDual_excludes (Bool.and_eq_true_iff.mp h).2 z hzero
  · intro r hr
    have hlist : rods.map (fun e => (e.src,e.dst)) = t.rods := hm.2.2 rfl
    apply hrod (r.src,r.dst)
    rw [← hlist]
    exact List.mem_map_of_mem hr
  · intro p hp
    have hget := List.mk_mem_zipIdx_iff_getElem?.mp hp
    have hindexed : (caps.map CapRow.arc)[p.2]? = some p.1.arc := by
      simp [List.getElem?_map,hget]
    have inBox := hc p.2 p.1.arc hindexed
    have hlen : caps.length = t.boundary-1 := by simpa [Leaf.key] using hm.2.1
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    exact ⟨x (p.2+1),inBox.1,inBox.2,hanchor p.2 (by omega)⟩

end DiskCovering.N13.Lower.Residual.Forest
