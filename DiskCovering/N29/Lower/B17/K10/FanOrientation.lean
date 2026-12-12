module

public import DiskCovering.N29.Lower.B17.K10.FanGlobal
public import DiskCovering.N29.Lower.B17.Fan.Faces

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners)
open Geometry.Basic (cross dot vsmul)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain
open Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter Central.Classification.SeventeenCentral Central.Classification.SeventeenCentral.Network DiskCovering.N29.Lower.Classification.OriginalArea Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

theorem positive_step (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (C : Central.Classification.SeventeenCentral.Annular.Chart D Q hb M.covering) (i : Slot) (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) :
    let a:=ownerAt D hb i
    let b:=ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)
    let z:=C.ears.w i
    0<cross (scaled d a) (scaled d b) ∧ 0<orient (scaled d z) (scaled d a) (scaled d b) := by
  let o:=ownerAt D hb;let s:=origins D hb;let Z:=fun k=>scaled d (o k);let v:=K11.Classification.SeventeenEleven.Ear.Many.next s i;let z:=C.ears.w i
  have own (j : Slot) : o j∈positiveOwners d:=(rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have zo (j) : z≠o j := by
    intro h
    apply C.ears.non i live
    change z ∈ positiveOwners d
    rw [h]
    exact own j
  have oi:=(rim17 D hb).1
  have ids (k : Slot) : k≠tip k ∧ k≠tip (tip k) ∧ tip k≠tip (tip k):=
    (by decide : ∀ k : Slot,k≠tip k ∧ k≠tip (tip k) ∧ tip k≠tip (tip k)) k
  have rim (j) : (o j,o (tip j))∈D.labels.2:=(rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have trueFace : ({o i,o v,z}:Finset (Fin n))∈D.labels.1 := by
    have faceEq : insert z ((K11.Classification.SeventeenEleven.Ear.Many.ends s i).image o) = ({o i,o v,z} : Finset (Fin n)) := by
      ext k
      simp only [K11.Classification.SeventeenEleven.Ear.Many.ends,Finset.image_insert,Finset.image_singleton,Finset.mem_insert,
        Finset.mem_singleton,show K11.Classification.SeventeenEleven.Ear.Many.next s i = v from rfl]
      tauto
    rw [←faceEq]
    exact C.ears.actual i live
  have one (k : Slot) : 0<cross (Z k) (Z (tip k)) := by
    have shift : cycleNext k=tip k:=(by decide : ∀ j : Slot,cycleNext j=tip j) k
    have ten : Central.Classification.SeventeenCentral.Network.rim C.labels=ownerAt D hb := funext C.labels.owner_at
    have arcs := ten ▸ C.arcs
    have diff : o k≠o (cycleNext k) := by rw [shift];exact oi.ne (ids k).1
    have raw:=DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross M arcs diff
    rw [shift] at raw
    have sc (a b : Point) : cross (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) a) (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) b)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*cross a b:=by dsimp [vsmul,cross];ring
    change 0<cross (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) _) (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) _);rw [sc];exact mul_pos (by norm_num [B18.Classification.Eighteen.Chord.q]) raw
  have raw : 0<cross (Z i) (Z v) ∧ 0<orient (d (o i)) (d (o v)) (d z) := by
    by_cases ear : i∈s
    · have cut : v=tip (tip i):=by simp [v,K11.Classification.SeventeenEleven.Ear.Many.next,ear,tip]
      rw [cut] at trueFace ⊢
      have real : triangle D hb i∈D.labels.1:=(Finset.mem_filter.mp ear).2
      have shape : triangle D hb i={o i,o (tip i),o (tip (tip i))}:=by simp [triangle,start,o,tip]
      rw [shape] at real
      have rimSign:=rim_positive M D.incidences.recurs real (rim i) (oi.ne (ids i).1) (oi.ne (ids i).2.1) (oi.ne (ids i).2.2)
      have unequal : ({o i,o (tip i),o (tip (tip i))}:Finset (Fin n))≠{o i,o (tip (tip i)),z} := by
        intro eq
        have zm : z∈({o i,o (tip i),o (tip (tip i))}:Finset (Fin n)):=by rw [eq];simp
        simp [zo] at zm
      have opposite:=D.incidences.recurs.original_opposite M real trueFace unequal
        (i:=o i) (j:=o (tip (tip i))) (k:=o (tip i)) (l:=z)
        (oi.ne (ids i).2.1) (oi.ne (ids i).1) (oi.ne (ids i).2.2.symm) (zo i).symm (zo _).symm
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have sign : 0<orient (d (o i)) (d (o (tip (tip i)))) (d z) := by
        have perm:=orient_swap (d (o i)) (d (o (tip i))) (d (o (tip (tip i))))
        change orient (d (o i)) (d (o (tip (tip i)))) (d (o (tip i)))*orient (d (o i)) (d (o (tip (tip i)))) (d z)<0 at opposite
        rw [perm] at opposite
        exact ((mul_neg_iff.mp opposite).resolve_left (fun t=>lt_asymm (neg_neg_of_pos rimSign) t.1)).2
      obtain ⟨w,_,rod⟩:=D.face_rods M.covering real
      let W:=vsmul (B18.Classification.Eighteen.Chord.q:ℝ) w
      have positive (j : Slot) (jm : o j∈({o i,o (tip i),o (tip (tip i))}:Finset (Fin n))) : 0<dot W (Z j):=by
        apply Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (by norm_num)
        · linarith only [DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.radius_large (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap) j]
        · rw [sqDist_swap]
          rw [one_pow]
          exact K11.Classification.SeventeenEleven.Domain.small M cap (rod _ jm).1
      have det : dot W (Z (tip i))*cross (Z i) (Z (tip (tip i)))=
          dot W (Z i)*cross (Z (tip i)) (Z (tip (tip i)))+dot W (Z (tip (tip i)))*cross (Z i) (Z (tip i)):=by dsimp [dot,cross];ring
      have g := add_pos (mul_pos (positive i (by simp)) (one (tip i))) (mul_pos (positive (tip (tip i)) (by simp)) (one i))
      exact ⟨(mul_pos_iff_of_pos_left (positive (tip i) (by simp))).mp (det ▸ g),sign⟩
    · have ordinary : v=tip i:=by simp [v,K11.Classification.SeventeenEleven.Ear.Many.next,ear]
      rw [ordinary] at trueFace ⊢
      exact ⟨one i,rim_positive M D.incidences.recurs trueFace (rim i) (oi.ne (ids i).1) (zo i).symm (zo _).symm⟩
  have cyc:=orient_rotate (d z) (d (o i)) (d (o v))
  refine ⟨raw.1,?_⟩
  change 0 < orient (vsmul (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q : ℝ) (d z))
    (vsmul (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q : ℝ) (d (o i)))
    (vsmul (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q : ℝ) (d (o v)))
  rw [scaled_orient,←cyc]
  exact mul_pos (by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]) raw.2

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
