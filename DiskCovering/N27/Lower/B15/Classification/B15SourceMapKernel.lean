module

public import DiskCovering.N27.Lower.B15.Residual.B15SupportRelabel
public import DiskCovering.N27.Lower.Residual.FramedSourceGraphMap

@[expose] public section

/-! A symbolic physical realization, proved for a variable source independently of the catalog. -/
namespace DiskCovering.N27.Classification.B15SourceRealization
open Residual SourceGraphMap B15SupportRelabel UnitDiskVoronoi

def label (v : ℕ) : Fin 27 := ⟨v%27,Nat.mod_lt _ (by decide)⟩
def ownerLabel (i : Fin 15) : Fin 27 := i.castAdd 12
def shellLabel (j : Fin 9) : Fin 27 := ⟨15+j.val,by omega⟩
def deepLabel (j : Fin 3) : Fin 27 := ⟨24+j.val,by omega⟩

def graph (r : B15SupportRelabel.Data) (d : Residual.Data) : SourceGraphMap.Graph 15 27 where
  owner := fun i => ![ownerLabel (ownerInv r (anchor r i)),
    ownerLabel (ownerInv r (nextOwner (anchor r i)))]
  adjacency := fun a b => d.geometry.faces.any (fun f => decide (a.val ∈ f ∧ b.val ∈ f))

def mapping (d : Residual.Data) : SourceGraphMap.Map 27 where
  center := label
  image := fun f j =>
    let row := d.geometry.faces.getD f []
    label (row.getD j.val (row.getD 0 0))

private theorem graph_owner_pair (r : B15SupportRelabel.Data) (d : Residual.Data) (j : Fin 15) :
    ((graph r d).owner j 0 = ownerLabel j ∧
      (graph r d).owner j 1 = ownerLabel (nextOwner j)) ∨
    ((graph r d).owner j 0 = ownerLabel (nextOwner j) ∧
      (graph r d).owner j 1 = ownerLabel j) := by
  change (ownerLabel (ownerInv r (anchor r j)) = ownerLabel j ∧
      ownerLabel (ownerInv r (nextOwner (anchor r j))) = ownerLabel (nextOwner j)) ∨
    (ownerLabel (ownerInv r (anchor r j)) = ownerLabel (nextOwner j) ∧
      ownerLabel (ownerInv r (nextOwner (anchor r j))) = ownerLabel j)
  rcases owner_edge r j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨
      congrArg ownerLabel ((congrArg (ownerInv r) h1.symm).trans (owner_left r j)),
      congrArg ownerLabel ((congrArg (ownerInv r) h2.symm).trans (owner_left r (nextOwner j)))⟩
  · exact Or.inr ⟨
      congrArg ownerLabel ((congrArg (ownerInv r) h2.symm).trans (owner_left r (nextOwner j))),
      congrArg ownerLabel ((congrArg (ownerInv r) h1.symm).trans (owner_left r j))⟩

private theorem list_getD_eq {α : Type*} (l : List α) (n : ℕ) (d x : α)
    (h : l[n]? = some x) : l.getD n d = x := by
  induction l generalizing n with
  | nil => simp at h
  | cons a as ih =>
      cases n with
      | zero => simp at h ⊢; exact h
      | succ k => simp at h ⊢; exact ih k h

private theorem face_shapes {α : Type*} (row : List α)
    (h : row.length = 2 ∨ row.length = 3) :
    (∃ a b, row = [a,b]) ∨ ∃ a b c, row = [a,b,c] := by
  cases row with
  | nil => simp at h
  | cons a tail =>
    cases tail with
    | nil => simp at h
    | cons b tail =>
      cases tail with
      | nil => exact Or.inl ⟨a,b,rfl⟩
      | cons c tail =>
        cases tail with
        | nil => exact Or.inr ⟨a,b,c,rfl⟩
        | cons d rest =>
          simp only [List.length_cons] at h
          omega

private theorem face_slots (row : List ℕ) (h : row.length = 2 ∨ row.length = 3) :
    (∀ k : Fin 3, row.getD k.val (row.getD 0 0) ∈ row) ∧
      ∀ v ∈ row, ∃ k : Fin 3, row.getD k.val (row.getD 0 0) = v := by
  rcases face_shapes row h with ⟨a,b,rfl⟩ | ⟨a,b,c,rfl⟩
  · constructor
    · intro k
      fin_cases k <;> simp
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  · constructor
    · intro k
      fin_cases k <;> simp
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩

theorem check_of_wellFormed (d : Residual.Data) (r : B15SupportRelabel.Data)
    (hd : d.check = true) (hB : d.geometry.B = 15) :
    (mapping d).check (graph r d) d = true := by
  have hwf := Residual.Data.check_sound hd
  rcases hwf with ⟨_, _, hN27, hfaces_wf, _, _, _⟩
  simp only [SourceGraphMap.Map.check, hd, Bool.true_and, decide_eq_true_eq]
  intro e _he
  have hmem : d.geometry.rods.get e ∈ d.geometry.rods := by simp
  rcases hr : d.geometry.rods.get e with ⟨hub, v⟩
  rw [hr] at hmem
  dsimp only [Residual.Geometry.rods] at hmem
  rcases List.mem_append.mp hmem with hfaces | hanchors
  · obtain ⟨⟨row, f⟩, hmem_zip, hmem_row⟩ := List.mem_flatMap.mp hfaces
    obtain ⟨w, hw_mem, hw_eq⟩ := List.mem_map.mp hmem_row
    cases hw_eq
    obtain ⟨hf_lt, hrow_eq⟩ := List.getElem?_eq_some_iff.mp
      (List.mk_mem_zipIdx_iff_getElem?.mp hmem_zip)
    have hrow_mem : row ∈ d.geometry.faces := hrow_eq ▸ List.getElem_mem hf_lt
    have hgetD : d.geometry.faces.getD f [] = row :=
      list_getD_eq d.geometry.faces f [] row (List.getElem?_eq_some_iff.mpr ⟨hf_lt, hrow_eq⟩)
    obtain ⟨hlen, _, hlt⟩ := hfaces_wf row hrow_mem
    obtain ⟨hslot_mem,hcover⟩ := face_slots row hlen
    have hval_mem : ∀ k : Fin 3, ((mapping d).image f k).val ∈ row := by
      intro k
      have hx : row.getD k.val (row.getD 0 0) ∈ row := hslot_mem k
      have hxlt : row.getD k.val (row.getD 0 0) < 27 := lt_of_lt_of_le (hlt _ hx) hN27
      simpa only [mapping, hgetD, label, Nat.mod_eq_of_lt hxlt] using hx
    refine ⟨?_, ?_⟩
    · obtain ⟨k,hk⟩ := hcover _ hw_mem
      refine ⟨k,?_⟩
      simp only [mapping,hgetD,hk]
    · intro i j
      exact Or.inr (by
        dsimp only [graph]
        exact List.any_eq_true.mpr ⟨row, hrow_mem, decide_eq_true ⟨hval_mem i, hval_mem j⟩⟩)
  · obtain ⟨k, hk, hmem_k⟩ := List.mem_flatMap.mp hanchors
    have hkB : k < 15 := by simpa only [hB] using List.mem_range.mp hk
    let j : Fin 15 := ⟨k, hkB⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_k
    rcases hmem_k with hk_eq | hk_eq
    · cases hk_eq
      refine ⟨j, rfl, ?_⟩
      have hc : (mapping d).center j.val = ownerLabel j := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt (by omega)
      rw [hc]
      rcases graph_owner_pair r d j with ⟨h0, _⟩ | ⟨_, h1⟩
      · exact Or.inl h0.symm
      · exact Or.inr h1.symm
    · cases hk_eq
      refine ⟨j, rfl, ?_⟩
      have hv_eq : (j.val + 1) % d.geometry.B = (nextOwner j).val := by
        rw [hB]; rfl
      have hc : (mapping d).center ((j.val + 1) % d.geometry.B) = ownerLabel (nextOwner j) := by
        apply Fin.ext
        change ((j.val + 1) % d.geometry.B) % 27 = (nextOwner j).val
        rw [hv_eq]
        exact Nat.mod_eq_of_lt (by have := (nextOwner j).isLt; omega)
      rw [hc]
      rcases graph_owner_pair r d j with ⟨_, h1⟩ | ⟨h0, _⟩
      · exact Or.inr h1.symm
      · exact Or.inl h0.symm

end DiskCovering.N27.Classification.B15SourceRealization
