module

public import DiskCovering.N20.Lower.Residual.RawTreeAdapter

@[expose] public section

/-! Pure route discovery for the actual reuse records.  Discovery has no
logical authority: every returned walk, owner mapping and chosen face route
is checked again by the semantic checker in `Transport`. -/

namespace DiskCovering.N20.Lower.Residual.Forest
open Classification.LiteralTransport Geometry.UnitDiskVoronoi

instance {F : ℕ} : Inhabited (FaceRoute F) := ⟨.pivot 0 (fun _ => [])⟩

def pathsFrom {B F : ℕ} (T : Network 20 B F) (start : Fin 20) :
    Array (Option (List (Hop F))) := Id.run do
  let mut paths : Array (Option (List (Hop F))) :=
    (Array.replicate 20 none).set! start.val (some [])
  let mut queue : Array (Fin 20) := #[start]
  for index in List.range 20 do
    match queue[index]? with
    | none => pure ()
    | some here =>
      let priorPath := (paths.getD here.val none).getD []
      for f in List.finRange F do
        for a in List.finRange 3 do
          if T.face f a = here then
            for b in List.finRange 3 do
              let next := T.face f b
              if (paths.getD next.val none).isNone then
                paths := paths.set! next.val (some (priorPath ++ [⟨f,a,b⟩]))
                queue := queue.push next
  return paths

def allPaths {B F : ℕ} (T : Network 20 B F) :
    Array (Array (Option (List (Hop F)))) :=
  (List.ofFn (fun start : Fin 20 => pathsFrom T start)).toArray

def getPath {F : ℕ} (paths : Array (Array (Option (List (Hop F)))))
    (a b : Fin 20) : List (Hop F) :=
  ((paths.getD a.val #[]).getD b.val none).getD []

def commonRouteSearch {B F : ℕ} (S T : Network 20 B F)
    (centerMap : Fin 20 → Fin 20) (f : Fin F) : List (Fin F) → Option (FaceRoute F)
  | [] => none
  | g :: rest =>
    let slot := fun j : Fin 3 =>
      ((List.finRange 3).find? (fun k => decide (T.face g k = centerMap (S.face f j)))).getD 0
    let route := FaceRoute.common g slot
    if faceRouteCheck S T centerMap f route then some route
    else commonRouteSearch S T centerMap f rest

def routeOptions {B F : ℕ} (S T : Network 20 B F) (centerMap : Fin 20 → Fin 20) :
    Array (List (FaceRoute F)) :=
  let paths := allPaths T
  (List.ofFn (fun f : Fin F =>
    match commonRouteSearch S T centerMap f (List.finRange F) with
    | some route => [route]
    | none => (List.finRange 3).map (fun p =>
        FaceRoute.pivot p (fun j => getPath paths
          (centerMap (S.face f p)) (centerMap (S.face f j)))))).toArray

def faceRouteCost {B F : ℕ} (S : Network 20 B F) (c : ForceCertificate)
    (f : Fin F) (route : FaceRoute F) : ℕ :=
  (c.rods.map (fun e =>
    if e.source = B+20+f.val then
      e.normBound * ((List.finRange 3).map (fun j =>
        if e.target = B+(S.face f j).val then faceWeight route j else 0)).sum
    else 0)).sum

def chooseFaceRoute {B F : ℕ} (S : Network 20 B F) (c : ForceCertificate)
    (f : Fin F) (options : List (FaceRoute F)) : FaceRoute F :=
  match options with
  | [] => default
  | first :: rest => rest.foldl (fun best next =>
      if faceRouteCost S c f next < faceRouteCost S c f best then next else best) first

def choosePlan {B F : ℕ} (S : Network 20 B F) (c : ForceCertificate)
    (options : Array (List (FaceRoute F))) : Fin F → FaceRoute F :=
  let chosen := (List.ofFn (fun f : Fin F =>
    chooseFaceRoute S c f (options.getD f.val []))).toArray
  fun f => chosen.getD f.val default

def builtRoutedCheck {n F : ℕ} (S T : Network 20 (n+1) F)
    (ed : Array (ℕ × ℕ)) (centerMap : Fin 20 → Fin 20)
    (options : Array (List (FaceRoute F)))
    (cycle : CycleCertificate) (b : AngleBox n) : Bool :=
  match ForceBuilder.build ed cycle b with
  | none => false
  | some c => routedLeafCheck S T centerMap (choosePlan S c options) c b

theorem builtRouted_sound {n F : ℕ} (S T : Network 20 (n+1) F)
    (ed : Array (ℕ × ℕ)) (centerMap : Fin 20 → Fin 20)
    (options : Array (List (FaceRoute F)))
    (cycle : CycleCertificate) (b : AngleBox n)
    (hc : builtRoutedCheck S T ed centerMap options cycle b = true)
    {r : ℝ} (x : Realization T r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ (27084817843999 : ℝ)/10^14)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i))
    (hu : InBox b u) : False := by
  cases hb : ForceBuilder.build ed cycle b with
  | none => simp [builtRoutedCheck,hb] at hc
  | some c =>
    exact routedLeaf_sound S T centerMap (choosePlan S c options) c b
      (by simpa [builtRoutedCheck,hb] using hc) x u hr hrU hbase hangle hu

theorem checkedRoutedTree_excludes {n F : ℕ} (S T : Network 20 (n+1) F)
    (ed : Array (ℕ × ℕ)) (centerMap : Fin 20 → Fin 20)
    (options : Array (List (FaceRoute F)))
    (nodes : Array (Node n CycleCertificate ℕ))
    (source target : DifferenceBounds n)
    (hsubset : refinesCheck target source = true)
    (hc : treeCheck nodes source (builtRoutedCheck S T ed centerMap options)
      (fun _ _ => false) = true)
    {r : ℝ} (x : Realization T r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ (27084817843999 : ℝ)/10^14)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i))
    (hM : InDifference target u) : False := by
  apply whole_tree_transport nodes source target
    (builtRoutedCheck S T ed centerMap options) (fun _ _ => false)
    (fun v => v = u) ?_ ?_ hsubset hc u rfl hM
  · intro data box v h hv hu
    subst v
    exact builtRouted_sound S T ed centerMap options data box h x u hr hrU hbase hangle hu
  · intro _ _ _ h
    simp at h

end DiskCovering.N20.Lower.Residual.Forest
