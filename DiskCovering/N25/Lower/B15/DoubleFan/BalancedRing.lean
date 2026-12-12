module

public import DiskCovering.N25.Lower.B15.DoubleFan.BalancedActual

@[expose] public section

/-! Only the original balanced outer annulus is supplied here. The ten
interior faces, the center embedding and the endpoint frame are constructed. -/

namespace DiskCovering.N25.Lower.B15.DoubleFan.Balanced

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

def ownerCode (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (s : Anchor) : Anchor :=
  ⟨(m.index s.val + (if m.reversed then 1 else 0)) % 15,by omega⟩

private theorem ownerInj (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) : Function.Injective (ownerCode m) := by
  intro i j he
  have hv := congrArg Fin.val he
  have hi := i.isLt
  have hj := j.isLt
  have hm := m.shift.isLt
  apply Fin.ext
  cases hr : m.reversed <;> simp [ownerCode,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr] at hv <;> omega

private theorem ownerRod (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (a b : Anchor)
    (h : b.val=a.val ∨ b.val=(a.val+1)%15) :
    (ownerCode m b).val = m.index a.val ∨ (ownerCode m b).val=(m.index a.val+1)%15 := by
  have ha := a.isLt
  have hb := b.isLt
  have hm := m.shift.isLt
  rcases h with h | h <;> cases hr : m.reversed <;>
    simp only [ownerCode,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr,Bool.false_eq_true,ite_false,ite_true,Fin.val_mk] <;> omega

def centerCode (base : Shell) (first : Bool) (x : DiskCovering.N25.Lower.B15.DoubleFan.Central.V) : DiskCovering.N25.Lower.B15.DoubleFan.Central.V :=
  if h : x.val<8 then DiskCovering.N25.Lower.B15.DoubleFan.Central.shell (base+⟨x.val,h⟩)
  else if first then x else Fin.ofNat 10 (17 - x.val)

private theorem centerInj (b : Shell) (v : Bool) : Function.Injective (centerCode b v) := by
  intro x y h
  have hx := x.isLt; have hy := y.isLt
  by_cases hx8 : x.val < 8 <;> by_cases hy8 : y.val < 8
  · simp only [centerCode, dite_eq_left hx8, dite_eq_left hy8, DiskCovering.N25.Lower.B15.DoubleFan.Central.shell] at h
    have hval := congrArg Fin.val h
    change (b + ⟨x.val, hx8⟩).val = (b + ⟨y.val, hy8⟩).val at hval
    have hb := b.isLt
    simp only [Fin.val_add] at hval
    exact Fin.ext (by omega)
  · simp only [centerCode, dite_eq_left hx8, dite_eq_right hy8] at h
    have hval := congrArg Fin.val h
    cases v <;> simp only [DiskCovering.N25.Lower.B15.DoubleFan.Central.shell, Fin.ofNat, Fin.val_mk, Bool.false_eq_true, ite_true, ite_false] at hval <;> omega
  · simp only [centerCode, dite_eq_right hx8, dite_eq_left hy8] at h
    have hval := congrArg Fin.val h
    cases v <;> simp only [DiskCovering.N25.Lower.B15.DoubleFan.Central.shell, Fin.ofNat, Fin.val_mk, Bool.false_eq_true, ite_true, ite_false] at hval <;> omega
  · simp only [centerCode, dite_eq_right hx8, dite_eq_right hy8] at h
    have hval := congrArg Fin.val h
    cases v <;> simp only [Fin.ofNat, Fin.val_mk, Bool.false_eq_true, ite_true, ite_false] at hval <;> exact Fin.ext (by omega)

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (hd : (deepSites C.center).card=2)

noncomputable def siteRaw (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) (v : Bool)
    (x : Site) : Fin C.m :=
  if hx : x.val<15 then C.boundary.owner (Fin.cast hB.symm (ownerCode m ⟨x.val,hx⟩))
  else DiskCovering.N25.Lower.B15.DoubleFan.Central.site C hB hd (centerCode b v ⟨x.val-15,by have := x.isLt; omega⟩)

private theorem disjointSites (i : Fin C.boundary.count) (a : DiskCovering.N25.Lower.B15.DoubleFan.Central.V) :
    C.boundary.owner i ≠ DiskCovering.N25.Lower.B15.DoubleFan.Central.site C hB hd a := by
  have h := Classification.GeneralCentralCoreActual.label_mem C C.centralBoundary (DiskCovering.N25.Lower.B15.DoubleFan.Central.parameters C hB hd) a
  have hi := C.centralCutData.interior h
  have hb := (C.boundary.owner_range _).2 ⟨i,rfl⟩
  intro he
  exact (mem_interiorSites.mp hi) (he ▸ hb)

noncomputable def sites (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) (v : Bool) : Site ↪ Fin C.m where
  toFun := siteRaw C hB hd m b v
  inj' := by
    intro i j he
    by_cases hi : i.val<15
    · by_cases hj : j.val<15
      · simp only [siteRaw,dite_eq_left hi,dite_eq_left hj] at he
        have hc := congrArg Fin.val (C.boundary.owner_injective he)
        have hh := ownerInj m (Fin.ext hc)
        exact Fin.ext (congrArg (Fin.val : Anchor → ℕ) hh)
      · simp only [siteRaw,dite_eq_left hi,dite_eq_right hj] at he
        exact False.elim (disjointSites C hB hd _ _ he)
    · by_cases hj : j.val<15
      · simp only [siteRaw,dite_eq_right hi,dite_eq_left hj] at he
        exact False.elim (disjointSites C hB hd _ _ he.symm)
      · simp only [siteRaw,dite_eq_right hi,dite_eq_right hj] at he
        have hh := centerInj b v ((DiskCovering.N25.Lower.B15.DoubleFan.Central.site C hB hd).injective he)
        have hv := congrArg Fin.val hh
        apply Fin.ext
        change i.val-15=j.val-15 at hv
        omega

theorem sites_owner (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) (v : Bool)
    (a : Anchor) (x : Site) (hx : x∈pair a) :
    HasOwner C (index C hB m a) (sites C hB hd m b v x) := by
  rcases Finset.mem_insert.mp hx with h | h
  · have hx' := congrArg Fin.val h
    change x.val = a.val%15 at hx'
    rw [Nat.mod_eq_of_lt a.isLt] at hx'
    have bound : x.val<15 := by rw [hx']; exact a.isLt
    let j : Anchor := ⟨x.val,bound⟩
    have he := ownerRod m a j (Or.inl hx')
    change HasOwner C _ (siteRaw C hB hd m b v x)
    rw [siteRaw,dite_eq_left bound]
    rcases he with he | he
    · exact Or.inl (congrArg C.boundary.owner (Fin.ext he))
    · apply Or.inr
      apply congrArg C.boundary.owner
      apply Fin.ext
      change (ownerCode m j).val=(m.index a.val+1)%C.boundary.count
      rwa [hB]
  · have hx' := congrArg Fin.val (Finset.mem_singleton.mp h)
    change x.val=(a.val+1)%15 at hx'
    have bound : x.val<15 := by omega
    let j : Anchor := ⟨x.val,bound⟩
    have he := ownerRod m a j (Or.inr hx')
    change HasOwner C _ (siteRaw C hB hd m b v x)
    rw [siteRaw,dite_eq_left bound]
    rcases he with he | he
    · exact Or.inl (congrArg C.boundary.owner (Fin.ext he))
    · apply Or.inr
      apply congrArg C.boundary.owner
      apply Fin.ext
      change (ownerCode m j).val=(m.index a.val+1)%C.boundary.count
      rwa [hB]

/-- Outer rows use only the 15 owners and the eight ordered shell sites;
this statement is independent of the names of the deep sites. -/
def RingSource (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) : Prop :=
  ∀ t ∈ ringFaces, ∃ f : VoronoiFace C.center, ∀ i ∈ t, siteRaw C hB hd m b true i ∈ f.val

private theorem ringBound : ∀ f ∈ ringFaces, ∀ x ∈ f, x.val < 23 := by
  intro f hf x hx
  simp only [ringFaces, List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hf
  have ho : ∀ k, (outer k).val < 23 := fun k => Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hs : ∀ s, (shell s).val < 23 := fun s => by have := s.isLt; simp [shell]; omega
  rcases hf with ⟨i, _, rfl | ⟨j, _, rfl⟩⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx <;>
    rcases hx with rfl | rfl | rfl <;>
    first | exact ho _ | exact hs _

theorem site_shell (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b i : Shell) (v : Bool) :
    siteRaw C hB hd m b v (shell i) = DiskCovering.N25.Lower.B15.DoubleFan.Central.site C hB hd (DiskCovering.N25.Lower.B15.DoubleFan.Central.shell (b+i)) := by
  have hi := i.isLt
  simp [siteRaw,shell,centerCode,DiskCovering.N25.Lower.B15.DoubleFan.Central.shell,hi]

private theorem site_deep (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) (v val : Bool) :
    siteRaw C hB hd m b v (deep val) =
      DiskCovering.N25.Lower.B15.DoubleFan.Central.site C hB hd (if (if val then v else !v) then 8 else 9) := by
  cases v <;> cases val <;> rfl

private theorem coordinate : ∀ (b s i : Shell), ((b+i)-(b+s)).val=(i.val+8-s.val)%8 := by
  decide +kernel

private theorem deep_free (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) (v : Bool) (i : Site)
    (h : i.val<23) : siteRaw C hB hd m b v i = siteRaw C hB hd m b true i := by
  by_cases ho : i.val<15
  · simp only [siteRaw,dite_eq_left ho]
  · have h8 : i.val-15<8 := by omega
    simp only [siteRaw,dite_eq_right ho,centerCode,dite_eq_left h8]

theorem ring_impossible (hn : ¬ DiskCovering.N25.Lower.B15.DoubleFan.Central.Chord C hB hd) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (b : Shell) (outside : RingSource C hB hd m b) : False := by
  classical
  obtain ⟨k,l,v,physical,_⟩ := DiskCovering.N25.Lower.B15.DoubleFan.Central.physical_fan C hB hd hn
  let s := k-b
  have hs : b+s=k := by dsimp [s]; abel
  let site := siteRaw C hB hd m b v
  have lift (a c d : Site) (f : VoronoiFace C.center) (eqf : f.val={site a,site c,site d}) :
      ∀ i ∈ ({a,c,d} : Face), site i ∈ f.val := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> rw [eqf] <;> simp
  apply impossible (C:=C) (hB:=hB) (s:=s) (l:=l)
  refine ⟨m,sites C hB hd m b v,sites_owner C hB hd m b v,?_⟩
  intro f hf
  change f ∈ (_ ++ _ ++ _ : List Face).toFinset at hf
  simp only [List.mem_toFinset,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with (ho | ⟨i,_,rfl⟩) | hcap
  · obtain ⟨g,hg⟩ := outside f ho
    refine ⟨g,fun i hi => ?_⟩
    change siteRaw C hB hd m b v i ∈ g.val
    rw [deep_free C hB hd m b v i (ringBound _ ho i hi)]
    exact hg i hi
  · let j := (b+i)-k
    have hj : k+j=b+i := by dsimp [j]; abel
    have hdif : j.val=(i.val+8-s.val)%8 := by
      change ((b+i)-k).val=_
      rw [←hs]
      exact coordinate b s i
    obtain ⟨g,hg⟩ := physical.1 j
    refine ⟨g,lift _ _ _ g ?_⟩
    change g.val={siteRaw C hB hd m b v _,siteRaw C hB hd m b v _,siteRaw C hB hd m b v _}
    rw [site_shell,site_shell,site_deep]
    rw [hj,hdif] at hg
    rw [show b+(i+1)=b+i+1 by abel]
    by_cases ht : (i.val+8-s.val)%8 < l.val+2 <;>
      simpa [ht] using hg
  · have cap (i : Shell) (j : Shell) (hc : k+j=b+i) (endpt : j=0 ∨ j.val=l.val+2) :
        ∃ g : VoronoiFace C.center, ∀ z ∈ ({shell i,23,24} : Face), site z ∈ g.val := by
      obtain ⟨g,hg⟩ := physical.2 j endpt
      refine ⟨g,lift _ _ _ g ?_⟩
      change g.val={siteRaw C hB hd m b v (shell i),siteRaw C hB hd m b v (deep true),
        siteRaw C hB hd m b v (deep false)}
      rw [site_shell,site_deep,site_deep]
      rw [hc] at hg
      cases v <;> simpa [Finset.pair_comm] using hg
    rcases hcap with rfl | rfl
    · exact cap s 0 (by simpa using hs.symm) (Or.inl rfl)
    · let j : Shell := ⟨l.val+2,by have := l.isLt; omega⟩
      apply cap _ j ?_ (Or.inr rfl)
      change k+j=b+(s + Fin.ofNat 8 (l.val + 2))
      have hj : Fin.ofNat 8 (l.val + 2) = j := Fin.ext (Nat.mod_eq_of_lt (by have := l.isLt; omega))
      rw [hj,←hs]
      abel

end DiskCovering.N25.Lower.B15.DoubleFan.Balanced
