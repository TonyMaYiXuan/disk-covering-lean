module

public import DiskCovering.N30.Lower.B18.K9.Shell.Source
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalNetwork

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open Classification.OwnerRealizations DiskCovering.Geometry.UnitDiskVoronoi

def wireRows (rows : List (List Nat)) : List (Nat × Nat) :=
  (List.range 18).flatMap (fun j => [(j, own j), (j, own (j+1))]) ++
    (List.range rows.length).flatMap (fun i =>
      ((rows[i]?).getD []).map (fun v => (48+i, v)))

namespace Table

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {hb : D.B=18}
    {rows : List (List Nat)} (A : Table D hb rows)

noncomputable def face (i : Fin 40) := Classical.choose (A.actual i)

noncomputable def pinIndex (i : Fin 18) : Fin D.B := (A.start + i).cast hb.symm

noncomputable def node (v : Nat) : Node D :=
  if h : v < 18 then .pin (A.pinIndex ⟨v,h⟩)
  else if v < 48 then .site (A.site v)
  else .joint (A.face (Fin.ofNat 40 (v-48)))

noncomputable def point (v : Nat) := (A.node v).point

theorem pin_point (i : Fin 18) :
    A.point i.val = D.boundary.switch (A.pinIndex i) := by
  simp [point,node,i.isLt,Classification.OwnerRealizations.Node.point]

private theorem site_node (v : Nat) (lo : 18≤v) (hi : v<48) : A.node v = .site (A.site v) := by
  simp [node,Nat.not_lt.mpr lo,hi]

private theorem own_node (j : Nat) :
    A.node (own j) = .site (D.boundary.owner (A.pinIndex (Fin.ofNat 18 j))) := by
  let i := Fin.ofNat 18 j
  have bounded := Nat.mod_lt j (by decide : 0<18)
  rw [A.site_node (own j) (by simp [own]) (by unfold own; omega)]
  exact congrArg Node.site (A.owners i)

private theorem next_pin (i : Fin 18) :
    D.boundary.next (A.pinIndex i) = A.pinIndex (i+1) := by
  have castnext (u : Fin 18) : D.boundary.next (u.cast hb.symm) = ((u+1).cast hb.symm) := by
    apply Fin.ext
    change (u.val+1)%D.B = (u.val+1)%18
    rw [hb]
  simp [pinIndex,castnext,add_assoc]

theorem wire_incident (e : Nat × Nat) (he : e ∈ wireRows rows) :
    Incident D (A.node e.1) (A.node e.2) := by
  rcases List.mem_append.mp he with before | inner
  · obtain ⟨j, hj, which⟩ := List.mem_flatMap.mp before
    have lt := List.mem_range.mp hj
    let i : Fin 18 := ⟨j,lt⟩
    have pin : A.node j = .pin (A.pinIndex i) := by simp [node,lt,i]
    have ix : Fin.ofNat 18 j = i := Fin.ext (Nat.mod_eq_of_lt lt)
    have ix' : Fin.ofNat 18 (j+1) = i+1 := Fin.ext rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl
    · change Incident D (A.node j) (A.node (own j))
      rw [pin,A.own_node,ix]
      exact Incident.before (D:=D) _
    · change Incident D (A.node j) (A.node (own (j+1)))
      rw [pin,A.own_node,ix',← A.next_pin]
      exact Incident.after (D:=D) _
  · obtain ⟨i, hi, member⟩ := List.mem_flatMap.mp inner
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp member
    have lt : i < 40 := by simpa [A.count] using List.mem_range.mp hi
    let j : Fin 40 := ⟨i,lt⟩
    have joint : A.node (48+i) = .joint (A.face j) := by
      simp [node,j,show ¬48+i<18 by omega,show ¬48+i<48 by omega,
        Fin.ofNat, Nat.mod_eq_of_lt lt]
    obtain ⟨lo,hi'⟩ := A.range j v hv
    change Incident D (A.node (48+i)) (A.node v)
    rw [joint,A.site_node v lo hi']
    exact Incident.face (D:=D) _ _ (Classical.choose_spec (A.actual j) v hv)

theorem wire_bound (e : Nat × Nat) (he : e ∈ wireRows rows) :
    sqDist (A.point e.1) (A.point e.2) ≤ D.rho ^ 2 :=
  (A.wire_incident e he).bound

end Table
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource
