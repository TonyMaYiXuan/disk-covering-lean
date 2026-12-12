module

public import DiskCovering.N28.Lower.B18.AdvanceWord
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OrientedLink
open Root (upperRadius)
open Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralBarrier DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.IndexedWords DiskCovering.N28.Lower.Energy.Area.Network
open SingleDeep.Links (Mask flags maskOf neighbor count site)
open scoped Classical
noncomputable section

/-- Original shell slot read at position i after reversing, then cutting at t. -/
def slot (b : Bool) (t i : Fin 9) : Fin 9 := if b then 8-(i+t) else i+t

private theorem directions : ∀ (t i : Fin 9),
    slot false t (i+1)=slot false t i+1 ∧ slot true t (i+1)+1=slot true t i := by decide +kernel

private theorem turns : ∀ (b : Bool) (t : Fin 9),
    (let l := if b then (List.finRange 9).reverse else List.finRange 9
     l.drop t.val ++ l.take t.val) = List.ofFn (slot b t) := by decide +kernel

private theorem pred_unique : ∀ i j : Fin 9,i+1=j+1 → i=j := by decide +kernel

def reading (o : Move) (i : Fin 9) := slot o.flip (Fin.ofNat 9 o.turn) i

theorem same_word (o : Move) (h : o.turn<9) (g : Fin 9 → Nat) :
    o.word (List.ofFn g)=List.ofFn (fun i => g (reading o i)) := by
  let t : Fin 9 := ⟨o.turn,h⟩
  have ht : Fin.ofNat 9 o.turn=t := Fin.ext (Nat.mod_eq_of_lt h)
  have hm := congrArg (List.map g) (turns o.flip t)
  rw [List.ofFn_eq_map] at hm
  simp only [List.map_append,List.map_drop,List.map_take,List.map_map] at hm
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  unfold DiskCovering.N28.Lower.Energy.Area.BandWords.Move.word reading
  rw [ht]
  cases hb : o.flip <;> simpa [hb,List.map_reverse,Function.comp_def,t] using hm

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def mask (h9 : A.rim.size=9) (o : Move) := maskOf (fun i => flags A h9 (reading o i))

theorem true_or_next (h9 : A.rim.size=9) (hd : (deepSites d).card=1)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (o : Move) (i : Fin 9) :
    neighbor (mask A h9 o) i=true ∨ neighbor (mask A h9 o) (i+1)=true := by
  simp only [mask,SingleDeep.Links.neighbor_maskOf]
  cases hi : flags A h9 (reading o i) with
  | true => exact Or.inl rfl
  | false =>
    obtain ⟨k,hk,hk',hnext,_⟩ := SingleDeep.Links.missed_ear A h9 hd hu hn _ hi
    right
    have h := directions (Fin.ofNat 9 o.turn) i
    cases hb : o.flip
    · rw [show reading o (i+1)=reading o i+1 by simpa [reading,hb] using h.1]
      exact hnext
    · have he : reading o (i+1)+1=reading o i := by simpa [reading,hb] using h.2
      rw [pred_unique _ _ (he.trans hk.symm)]
      exact hk'

theorem ear_face (h9 : A.rim.size=9) (hd : (deepSites d).card=1)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (o : Move) (i : Fin 9)
    (hi : neighbor (mask A h9 o) (i+1)=false) :
    {site A h9 (reading o i),site A h9 (reading o (i+2)),site A h9 (reading o (i+1))} ∈ voronoiFaces d := by
  simp only [mask,SingleDeep.Links.neighbor_maskOf] at hi
  obtain ⟨k,hk,_,_,ear⟩ := SingleDeep.Links.missed_ear A h9 hd hu hn _ hi
  have hi2 : i+2=i+1+1 := (by decide +kernel : ∀ j : Fin 9,j+2=j+1+1) i
  rw [hi2]
  have h := directions (Fin.ofNat 9 o.turn) i
  have h' := directions (Fin.ofNat 9 o.turn) (i+1)
  cases hb : o.flip
  · have a : reading o (i+1)=reading o i+1 := by simpa [reading,hb] using h.1
    have b : reading o (i+1+1)=reading o (i+1)+1 := by simpa [reading,hb] using h'.1
    rw [←pred_unique _ _ (hk.trans a),b]
    exact ear
  · have a : reading o (i+1)+1=reading o i := by simpa [reading,hb] using h.2
    have b : reading o (i+1+1)+1=reading o (i+1) := by simpa [reading,hb] using h'.2
    rw [pred_unique _ _ (b.trans hk.symm),←a,Finset.insert_comm]
    exact ear

end
end DiskCovering.N28.Lower.B18.OrientedLink
