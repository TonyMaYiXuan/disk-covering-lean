module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt turnLimit)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.K11.Classification.SeventeenEleven.Ear B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain
open B17.Classification.SeventeenEleven.Ear.Compound Exact.Interval
open scoped Classical BigOperators

abbrev Radial := Fin 128
abbrev PhaseBin := Fin 2048

def edge (j : ℕ) : ℚ := ownerRange.lo+(ownerRange.hi-ownerRange.lo)*(j:ℚ)^2/128^2
def bin (i : Radial) : Bounds := ⟨edge i.val,edge (i.val+1)⟩
def angleEdge (k : ℕ) : ℚ := (k:ℚ)/2048
def floorRat (q : ℚ) : ℚ := (⌊10^9*q⌋:ℚ)/10^9
def upperRat (q : ℚ) : ℚ := -floorRat (-q)
def band (j : PhaseBin) : Band :=
  let l:=angleEdge j.val
  let h:=angleEdge (j.val+1)
  ⟨l,h,floorRat (Exact.Interval.RationalTrig.sinRadianBounds h).1,upperRat (Exact.Interval.RationalTrig.cosRadianBounds l).2,
    floorRat (Exact.Interval.RationalTrig.cosRadianBounds h).1⟩

theorem rounded (x : ℚ) : floorRat x≤x ∧ x≤upperRat x := by
  have h (y : ℚ) : floorRat y≤y := by
    unfold floorRat;apply (div_le_iff₀ (by norm_num)).mpr
    rw [mul_comm y]
    exact Int.floor_le (10^9*y)
  exact ⟨h x,by unfold upperRat;linarith only [h (-x)]⟩

theorem band_valid (j : PhaseBin) : valid (band j)=true := by
  apply decide_eq_true
  have h : (j.val:ℚ)+1≤2048 := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  unfold band angleEdge
  refine ⟨by positivity,by push_cast;linarith,by push_cast;linarith,?_,?_,?_⟩
  · exact (rounded _).1
  · exact (rounded _).2
  · exact (rounded _).1

noncomputable section
private theorem finite_cover {N : ℕ} (hN : 0<N) (g : ℕ→ℚ) (x : ℝ) (lo : (g 0:ℝ)≤x) (hi : x≤(g N:ℝ)) :
    ∃ i : Fin N,(g i.val:ℝ)≤x ∧ x≤(g (i.val+1):ℝ) := by
  by_contra missing
  have step (j : ℕ) : j<N → (g (j+1):ℝ)<x := by
    induction j with
    | zero => intro hn;by_contra! h;exact missing ⟨⟨0,hn⟩,lo,h⟩
    | succ j ih => intro hn;by_contra! h;exact missing ⟨⟨j+1,hn⟩,(ih (by omega)).le,h⟩
  have endpt:=step (N-1) (by omega)
  rw [Nat.sub_add_cancel hN] at endpt;exact hi.not_gt endpt

theorem radial_cover {x : ℝ} (h : Contains ownerRange x) : ∃ i : Radial,Contains (bin i) x := by
  apply finite_cover (by decide : 0<128) edge x
  · simpa [edge] using h.1
  · have eq : edge 128=ownerRange.hi := by unfold edge;ring
    rw [eq];exact h.2

theorem phase_cover {t : ℝ} (pos : 0≤t) (hi : t≤1) : ∃ j : PhaseBin,
    ((band j).l:ℝ)≤t ∧ t≤((band j).h:ℝ) := by
  apply finite_cover (by decide : 0<2048) angleEdge t <;> norm_num [angleEdge] <;> assumption

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {hb : (positiveOwners d).card=17}

theorem subdivision (E : B17.K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (i : Slot) (live : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) : ∃ x y : Radial,∃ j : PhaseBin,
    Contains (bin x) (length (scaled d (ownerAt D hb i))) ∧
    Contains (bin y) (length (scaled d (ownerAt D hb (B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))) ∧
    ((band j).l:ℝ)≤B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i ∧ B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i≤((band j).h:ℝ) := by
  let S:=origins D hb;let dest:=B17.K11.Classification.SeventeenEleven.Ear.Many.next S i
  let Z:=fun i=>scaled d (ownerAt D hb i)
  have radii:=owner_radii D hb M coarse cap
  obtain ⟨x,hx⟩:=radial_cover (radii i);obtain ⟨y,hy⟩:=radial_cover (radii dest)
  obtain ⟨T,_⟩:=D.incidences.recurs.original_orientation M
  have h:=original E M coarse cap T i live
  have cap' : B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i≤1 := by
    obtain ⟨a,ha⟩:=B17.Classification.SeventeenThreeEars.cover (radii i)
    obtain ⟨b,rb⟩:=B17.Classification.SeventeenThreeEars.cover (radii dest)
    have lim (jump : Bool) (H : B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i≤B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit jump (length (Z i))+B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit jump (length (Z dest))) : B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i≤1 := by
      obtain ⟨ok1,p1⟩:=B17.Classification.SeventeenThreeEars.rows jump a;obtain ⟨ok2,p2⟩:=B17.Classification.SeventeenThreeEars.rows jump b
      have u:=add_le_add (B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound ok1 p1 ha) (B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound ok2 p2 rb)
      have atTheta (k : Fin 48) : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.theta jump).get k=B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump (B17.Classification.SeventeenThreeEars.cell k) := by
        change (Vector.ofFn (fun j => B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump (B17.Classification.SeventeenThreeEars.cell j)))[k.val]=_
        exact Vector.getElem_ofFn k.isLt
      have top : B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump (B17.Classification.SeventeenThreeEars.cell a)+B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump (B17.Classification.SeventeenThreeEars.cell b)≤1 := by
        have h := (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.grid false jump a b).1
        change (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.theta jump).get a+(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.theta jump).get b≤1 at h
        rw [atTheta,atTheta] at h
        exact h
      have upper : ((B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump (B17.Classification.SeventeenThreeEars.cell a):ℝ)+(B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump (B17.Classification.SeventeenThreeEars.cell b):ℝ))≤1 := by
        have h := (Rat.cast_le (K:=ℝ)).2 top
        push_cast at h
        exact h
      exact H.trans (u.trans upper)
    by_cases k : i∈S
    · apply lim true
      have skip:=B17.Classification.SeventeenThreeEars.skip radii M cap k
      simpa [B17.K11.Classification.SeventeenEleven.Ear.Many.advance,S,k,Z,dest,B17.K11.Classification.SeventeenEleven.Ear.Many.next,tip,nextOwner,B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit,show i+1+1=i+2 by abel] using skip.2
    · exact lim false (h.2.2.2.2.2.2.2 k)
  obtain ⟨j,range⟩:=phase_cover h.1 cap'
  exact ⟨x,y,j,hx,hy,range⟩

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
