module

public import DiskCovering.N27.Lower.B14.Area14.RingSound
public import DiskCovering.N27.Lower.B14.Area14.RingCut

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

open DiskCovering.N27.Area.B14

theorem reframe_ring (w : List Nat) (c : Cut) (h : c.Binds w)
    {s : ℝ} {z : Nat → Point} (r : Ring w s z) : Ring (c.apply w) s ((c.frame w).place z) := by
  obtain ⟨hlen,hq,ha,hs,hfaces⟩ := h
  let f := c.frame w
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [Pullback.unit]
    exact r.unit _ (hq i (List.mem_range.mpr hi)).1
  · intro i hi e he
    rw [Pullback.distance]
    have h := hq i (List.mem_range.mpr hi)
    exact r.arms _ h.1 _ (h.2 e he)
  · intro a haf
    rw [faces_full] at haf
    obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp haf
    obtain ⟨j,_,hj,b,hb,hmap⟩ := hfaces i hi a ha
    have hmem : b ∈ faces false w := by
      rw [faces_full]
      exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,hb⟩
    obtain ⟨p,hp⟩ := r.face b hmem
    refine ⟨mirror f.reverse p,?_⟩
    intro v hv
    have hphysical := hp (f.label v) (hmap.mem_iff.mp (List.mem_map.mpr ⟨v,hv,rfl⟩))
    change sqDist (mirror f.reverse p) (mirror f.reverse (z (f.label v))) ≤ s^2
    cases f.reverse <;> simp [mirror,sqDist] at hphysical ⊢ <;> nlinarith only [hphysical]
  · rw [Pullback.area _ z hs,hlen]
    exact r.shell
  · rw [Pullback.area _ z ha]
    exact r.lower

end DiskCovering.N27.Classification.Area14
