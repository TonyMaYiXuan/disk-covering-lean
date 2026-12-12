module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxShell

@[expose] public section
namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog B18.K9.Shell.Ears.NinePath.Ring B18.K9.Shell.Ears.NinePath.Ring.Ledgers DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators

structure StarTerm where
  vertex : Vertex
  key : K11.Star.ElevenLow.Key
  angle : Int
  mass : Nat

def starting : Rates := ⟨fun _=>100000,fun i=>if tip i then -54000 else 0,fun _=>0⟩
def StarTerm.site (s : StarTerm) := innerIndex s.vertex
def StarTerm.iso (s : StarTerm) : ℚ := (K11.Star.ElevenLow.coefficient s.key:ℚ)/100000
def raised (R : Rates) (s : StarTerm) : Rates :=
  ⟨fun t=>R.area t-(if s.site∈t then (s.mass:Int) else 0),
   fun i=>R.angle i+(if i=s.site then s.angle else 0),
   fun i=>R.side i+(if i=s.site then (s.mass:ℚ)*s.iso else 0)⟩
def starring : List StarTerm→Rates
  | []=>starting
  | s::ss=>raised (starring ss) s

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (C : Data M.diagram.center (originalBlock M.root))
variable (hk : C.size=11) (two : (deepSites M.diagram.center).card=2) (p : Placement)
local notation "D" => M.diagram
local notation "A" => areaAt M C hk two p
local notation "O" => ownerAt M C hk two p
local notation "θ" => theta M C hk two p
local notation "sq" => square M C hk two p
local notation "W" => localValue M C hk two p

theorem starting_bill (t : Tile) : W starting t=100000*(A t-0.54*O t) := by
  unfold localValue
  have item (i : Site) : (starting.angle i:ℝ)*θ t i+(starting.side i:ℝ)*sq i t =
      -54000*(if tip i then θ t i else 0) := by
    cases h:tip i <;> simp [starting,h]
  simp_rw [item]
  rw [←Finset.mul_sum]
  simp only [starting,Int.cast_ofNat,ownerAt]
  ring

def starIncome (s : StarTerm) (t : Tile) :=
  (s.angle:ℝ)*θ t s.site+(s.mass:ℝ)*((s.iso:ℝ)*sq s.site t-A t)

theorem add_star (s : StarTerm) (R : Rates) (t : Tile) :
    W (raised R s) t = W R t+(if s.site∈t then starIncome M C hk two p s t else 0) := by
  have item (i : Site) :
      ((raised R s).angle i:ℝ)*θ t i+((raised R s).side i:ℝ)*sq i t =
      ((R.angle i:ℝ)*θ t i+(R.side i:ℝ)*sq i t)+
        (if i=s.site then (s.angle:ℝ)*θ t i+(s.mass:ℝ)*(s.iso:ℝ)*sq i t else 0) := by
    by_cases h:i=s.site
    · simp [raised,h]; ring
    · simp [raised,h]
  simp only [localValue]
  simp_rw [item]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
  by_cases h:s.site∈t
  · simp [h,raised,starIncome]; ring
  · simp [h,raised]

theorem star_income (T : Chart M C hk two p) (s : StarTerm) (actual : closedStar M C hk two p s.vertex)
    (deg : (meeting p.model s.site).card=K11.Star.ElevenLow.degree s.key) :
    (s.angle:ℝ)*(2*Real.pi) ≤ ∑t∈meeting p.model s.site,starIncome M C hk two p s t := by
  obtain ⟨angle,bound⟩:=bounds_at M C hk two p T s.vertex actual
  have b:=bound s.key deg
  have n:(0:ℝ)≤s.mass:=Nat.cast_nonneg _
  have scale:=mul_le_mul_of_nonneg_left b n
  simp only [starIncome,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,StarTerm.iso,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  change (∑t∈meeting p.model s.site,θ t s.site)=_ at angle
  rw [angle]
  dsimp only [StarTerm.site]
  linarith only [scale]

theorem stars_income (T : Chart M C hk two p) (ss : List StarTerm)
    (law : ∀s∈ss,closedStar M C hk two p s.vertex ∧ (meeting p.model s.site).card=K11.Star.ElevenLow.degree s.key)
    (e : Bool) (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q D) (flag : ears D=if e then 1 else 0) :
    100000*(floor e:ℝ)+((ss.map StarTerm.angle).sum:ℝ)*(2*Real.pi)≤∑t∈tiles p.model,W (starring ss) t := by
  induction ss with
  | nil =>
    simp only [starring,starting_bill,List.map_nil,List.sum_nil,Int.cast_zero,zero_mul,add_zero,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (compulsory M C hk two p hm hb whole T e flag) (by norm_num)
  | cons s ss ih =>
    obtain ⟨full,deg⟩:=law s List.mem_cons_self
    have old:=ih (fun a ha=>law _ (List.mem_cons_of_mem _ ha))
    have gain:=star_income M C hk two p T s full deg
    simp only [starring,add_star,Finset.sum_add_distrib,←Finset.sum_filter,List.map_cons,List.sum_cons,Int.cast_add]
    change _≤(∑t∈tiles p.model,W (starring ss) t)+(∑t∈meeting p.model s.site,starIncome M C hk two p s t)
    linarith only [old,gain]
end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
