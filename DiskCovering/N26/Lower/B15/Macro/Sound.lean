module

public import DiskCovering.N26.Lower.B15.Macro.Lower

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {s : Pattern} (T : Realization D s)

def posFace (j : Slot) : Point :=
  if h : s.faces.getD j.val ∅ ∈ s.faces then D.witness ((T.faces _ h).choose) else (0,0)

def placement (v : Vertex) : Point :=
  if h : v.val<16 then posFace T ⟨v.val,h⟩
  else if h' : v.val<42 then D.center (T.label ⟨v.val-16,by omega⟩)
  else pinPoint T ⟨v.val-42,by omega⟩

theorem at_face (i : Slot) : placement T (faceIx i)=posFace T i := by
  simp [placement,faceIx,i.isLt]
theorem at_site (i : Center) : placement T (siteIx i)=D.center (T.label i) := by
  have h : 16+i.val<42 := by omega
  simp [placement,siteIx,h]
theorem at_pin (i : Pin) : placement T (pinIx i)=pinPoint T i := by
  have h : ¬42+i.val<16 := by omega
  simp [placement,pinIx,h]

theorem charge_valid (c : Paid) (hc : possible s c=true) (cap : R≤workingUpper) :
    Energy.Schur.Exact.HermitianSchur.eval (placement T) (source.row c.charge).terms ≤
      ((source.row c.charge).upper:ℝ) := by
  have hu : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
  have hr := mul_self_le_mul_self D.radius_nonneg (D.rho_lt.trans_le cap).le
  cases c with
  | norm i neg =>
    have h := D.boundary.switch_unit (T.arc i)
    cases neg <;> simp [Paid.charge,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,
      at_pin,pinPoint,h]
  | edgePin i b =>
    have ha := cell_distance_le D.covering (D.boundary.switch_cells (T.arc i)).1
    have hb := cell_distance_le D.covering (D.boundary.switch_cells (T.arc i)).2
    cases b
    · simpa [Paid.charge,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,
        at_pin,at_site,pinPoint,rightSite,hu,T.outer,sq] using ha.trans (by simpa only [sq] using hr)
    · have forward : T.arc (i+1) = D.boundary.next (T.arc i) := by simpa using T.forward i
      simp [Paid.charge,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,
        at_pin,at_site,pinPoint,rightSite,hu,T.outer,forward,sq]
      exact hb.trans (by simpa only [sq] using hr)
  | corner j v =>
    have mem : v∈s.faces.getD j.val ∅ := of_decide_eq_true hc
    have hf : s.faces.getD j.val ∅ ∈ s.faces := by
      by_cases hi : j.val<s.faces.length
      · simp [List.getD,hi]
      · simp [List.getD,hi] at mem
    have h := D.witness_rods _ ((T.faces _ hf).choose_spec v mem)
    have placed : posFace T j = D.witness ((T.faces _ hf).choose) := by
      unfold posFace
      rw [dite_eq_left hf]
    simp only [Paid.charge,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,
      at_face,at_site,placed,Rat.cast_one,Rat.cast_mul,one_mul,add_zero,hu,sq]
    exact h.trans (by simpa only [sq] using hr)

theorem packet_sound (p : Packet) (verified : p.verified=true) (Z : Realization D p.pattern)
    (cap : R≤workingUpper) : False := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp verified
  apply DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.sound source p.denominator (chord p.pricedChord) (floorPrice p.pricedChord)
    p.charges h₂ (placement Z)
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact charge_valid Z a.2 (List.all_eq_true.mp h₁ a ha) cap
  · simpa only [source,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum,cycleEdges,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,at_pin] using lower Z p.pricedChord cap

def names (data : Payload) : List Pattern := ((unpack data).getD []).map Packet.pattern

include T in
theorem block_sound (data : Payload) (h : accepted data=true) (hs : s∈names data)
    (cap : R≤workingUpper) : False := by
  cases he : unpack data with
  | none => simp [accepted,he] at h
  | some ps =>
    have hall : ps.all Packet.verified=true := by simpa [accepted,he] using h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (by simpa [names,he] using hs : s∈ps.map Packet.pattern)
    exact packet_sound p (List.all_eq_true.mp hall p hp) T cap

end
end DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
