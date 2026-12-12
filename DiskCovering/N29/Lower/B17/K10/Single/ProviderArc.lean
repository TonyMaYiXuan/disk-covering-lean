module

public import DiskCovering.N29.Lower.B17.K10.Single.ProviderWindows
public import DiskCovering.N29.Lower.B17.K10.Single.PairDeep
public import DiskCovering.N29.Lower.Exact.CirclePhaseSupport

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderArc
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length length_nonneg)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.Exact.CirclePhaseSupport DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength
open scoped BigOperators Classical Fin.NatCast

def floorR : ℚ:=q-1
def ceilR : ℚ:=441631/100000
def ceiling (p:Phase) : ℚ:=max (floorR^2*p.intercept) (ceilR^2*p.intercept)

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem projection {x y:Point} {g:ℝ} (p:Phase) (ok:supported p=true)
    (lower:(p.lo:ℝ)≤g) (b:g≤(p.hi:ℝ))
    (rx:(floorR:ℝ)≤length x ∧ length x≤(ceilR:ℝ))
    (ry:(floorR:ℝ)≤length y ∧ length y≤(ceilR:ℝ))
    (cs:dot x y=length x*length y*Real.cos (2*Real.pi*g))
    (sn:cross x y=length x*length y*Real.sin (2*Real.pi*g)) :
    -(p.cosine:ℝ)*dot x y-(p.sine:ℝ)*cross x y≤(ceiling p:ℝ):=by
  let a:=length x*length y
  have pos : 0≤a:=mul_nonneg (length_nonneg _) (length_nonneg _)
  have low : (floorR:ℝ)^2≤a:=by
    rw [pow_two];exact mul_le_mul rx.1 ry.1 (by norm_num [floorR,q]) (length_nonneg _)
  have high : a≤(ceilR:ℝ)^2:=by
    rw [pow_two];exact mul_le_mul rx.2 ry.2 (length_nonneg _) (by norm_num [ceilR])
  have cost := mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.Exact.CirclePhaseSupport.support p ok lower b) pos
  rw [cs,sn]
  change -(p.cosine:ℝ)*(a*Real.cos _)-(p.sine:ℝ)*(a*Real.sin _)≤_
  rw [show -(p.cosine:ℝ)*(a*Real.cos (2*Real.pi*g))-(p.sine:ℝ)*(a*Real.sin (2*Real.pi*g)) =
      a*(-(p.cosine:ℝ)*Real.cos (2*Real.pi*g)-(p.sine:ℝ)*Real.sin (2*Real.pi*g)) by ring]
  apply cost.trans
  dsimp only [ceiling];push_cast
  rcases le_total (0:ℝ) (p.intercept:ℝ) with hi|lo
  · exact (mul_le_mul_of_nonneg_right high hi).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right low lo).trans (le_max_left _ _)

theorem original (A:Drawn C) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:EarOffset (origins D hb) C.frame C.cumulative) (run:∀ j,paidRun C.cumulative j≤3)
    (j:Slot10) (h:Fin 11) (p:Phase) (ok:supported p=true)
    (lo:p.lo≤max 0 (1-((10-h.val:Nat):ℚ)*ownerCap)) (hi:min 1 (h.val*ownerCap)≤p.hi) :
    (let x:=A.V (ownerNode j);let y:=A.V (ownerNode (j+(h.val:Slot10)));
    -(p.cosine:ℝ)*dot x y-(p.sine:ℝ)*cross x y≤(ceiling p:ℝ)):=by
  obtain ⟨l,u,cs,sn⟩:=provider_window A M coarse cap E run j h
  have low:(p.lo:ℝ)≤max 0 (1-((10-h.val:Nat):ℝ)*(ownerCap:ℝ)):=by exact_mod_cast lo
  have high:min 1 (h.val*(ownerCap:ℝ))≤(p.hi:ℝ):=by exact_mod_cast hi
  have radii(t:Slot10) : (floorR:ℝ)≤length (A.V (ownerNode t)) ∧ length (A.V (ownerNode t))≤(ceilR:ℝ):=by
    simpa only [floorR,ceilR,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using (ar_radii A M coarse cap t).1
  exact projection p ok (low.trans l) (u.trans high) (radii j) (radii _) cs sn
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderArc
