/- Source only. The literal B10 ordinary collar contains no finite
prefix mark except its own selected critical-orbit value. The terminal
metric piece plus its literal affine radial completion consequently
has the same proper landing class as any other tail from that SAME
start in this collar. This does not erase earlier winding. -/
module
public import GeneralMultibrot.ActualB10PhysicalSidePaths
public import GeneralMultibrot.ActualPhaseAB10PostcriticalClass
public import GeneralMultibrot.ActualB13TopologicalMarkedDiskClass
public import GeneralMultibrot.ActualB13TowerTerminalGeometry
public import GeneralMultibrot.ActualB13B10ClassBridge
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 4000000

theorem actual_B10_ordinary_collar_sole_prefix
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R γ)(hc:c∈RepellingInfinite d)
    (n:ℕ)(i:Fin (T.p n)){r s:ℝ}(hs:s≤T.h n (T.idx n i))
    (hCollar:roundInside (T.K n i) (T.θ n i) r⊆Lower (T.K n i) (T.P n (T.idx n i)) s):
    roundInside (T.K n i) (T.θ n i) r∩finitePostcritical d c (T.p n)⊆
      {criticalOrbit d c (i.val+1)}:=by
  rintro z ⟨hz,⟨k,hk,rfl⟩⟩
  let j:Fin (T.p n):=⟨k-1,by have:=hk.1;have:=hk.2;omega⟩
  have hk':k=j.val+1:=by dsimp[j];have:=hk.1;omega
  have hJ:criticalOrbit d c k∈T.K n j:=by
    rw[hk'];exact actual_tower_prefix_point_mem_own_flower T n j
  have hI:criticalOrbit d c k∈T.K n i:=by
    rcases hCollar hz with h|⟨u,hu,he⟩
    · exact h
    · have H: T.P n (T.idx n i) u∈flowerComplement
          (p:=T.p n) (q:=T.q n) (T.L (n+1)) 1:=
        (T.endMark n i).af.maps (S_mono hs hu)
      rw[he] at H
      exact False.elim (H.2 (mem_iUnion.2 ⟨j,hJ⟩))
  have hDis:Pairwise (Disjoint on fun v:Fin (T.p n)=>T.K n v):=by
    intro v w hne
    exact (M.disjoint n hne).mono
      (by rw[(M.jordan n v).2];exact subset_union_left)
      (by rw[(M.jordan n w).2];exact subset_union_left)
  have he:i=j:=by
    by_contra hne
    exact disjoint_left.1 (hDis hne) hI hJ
  exact mem_singleton_iff.2 (congrArg (criticalOrbit d c) (hk'.trans (congrArg (fun v:Fin (T.p n)=>v.val+1) he.symm)))

/-- The bound in the actual B10 side-path producer is specifically
1/(4B). No separate ring-height hypothesis is required for that
literal returned collar. -/
theorem actual_B10_produced_ordinary_collar_sole_prefix
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R γ)(hc:c∈RepellingInfinite d)
    (hB:0<B)(n:ℕ)(i:Fin (T.p n)){r:ℝ}
    (hCollar:roundInside (T.K n i) (T.θ n i) r⊆Lower (T.K n i) (T.P n (T.idx n i)) (1/(4*B))):
    roundInside (T.K n i) (T.θ n i) r∩finitePostcritical d c (T.p n)⊆
      {criticalOrbit d c (i.val+1)}:=by
  apply actual_B10_ordinary_collar_sole_prefix T M hc n i _ hCollar
  exact (show (1/(4*B):ℝ)≤1/B from by
    exact div_le_div_of_nonneg_left zero_le_one hB (by nlinarith)).trans
    (T.height_lower hB hc n i)

theorem actual_B10_terminal_radial_completion_class
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R γ)(hc:c∈RepellingInfinite d)
    (n:ℕ)(i:Fin (T.p n)){r s ρ:ℝ}(hr:1<r)(hρ:0<ρ)(hs:s≤T.h n (T.idx n i))
    (hCollar:roundInside (T.K n i) (T.θ n i) r⊆Lower (T.K n i) (T.P n (T.idx n i)) s)
    {x:ℂ}{g h:ℝ→ℂ}
    (G:FullPath (roundInside (T.K n i) (T.θ n i) r\{criticalOrbit d c (i.val+1)})
      x (criticalOrbit d c (i.val+1)+(ρ:ℂ)) g)
    (hRad:∀t∈I₁,criticalOrbit d c (i.val+1)+(((1-t)*ρ:ℝ):ℂ)∈
      roundInside (T.K n i) (T.θ n i) r)
    (H:LandedPath (roundInside (T.K n i) (T.θ n i) r\{criticalOrbit d c (i.val+1)})
      x (criticalOrbit d c (i.val+1)) h):
    Lnd (finitePostcritical d c (T.p n))ᶜ
      (join g (fun t:ℝ=>criticalOrbit d c (i.val+1)+(((1-t)*ρ:ℝ):ℂ))) h:=by
  let K:=T.K n i
  let U:=roundInside K (T.θ n i) r
  let z:=criticalOrbit d c (i.val+1)
  have hZK:z∈K:=actual_tower_prefix_point_mem_own_flower T n i
  have hGeo:=T.flower_geometry hc n i
  obtain ⟨D₀,hKU,_,_⟩:=GeneralMultibrot.ActualDLOldHoleClamp.actual_round_disk_jordan hGeo.1 hGeo.2.1 hGeo.2.2.2.nonempty (T.exterior n i) hr
  obtain ⟨D⟩:=actual_disk_coordinates D₀.isOpen D₀.isSimplyConnected D₀.isBounded (hKU hZK)
  have hRadL:LandedPath (U\{z}) (z+(ρ:ℂ)) z
      (fun t:ℝ=>z+(((1-t)*ρ:ℝ):ℂ)):=by
    refine ⟨by fun_prop,?_,by simp,by simp⟩
    intro t ht
    refine ⟨hRad t (landed_sub ht),?_⟩
    intro he
    have he':z+(((1-t)*ρ:ℝ):ℂ)=z:=mem_singleton_iff.1 he
    have heC:(((1-t)*ρ:ℝ):ℂ)=0:=add_left_cancel (he'.trans (add_zero z).symm)
    have he'':((1-t)*ρ:ℝ)=0:=by exact_mod_cast heC
    exact (mul_pos (sub_pos.2 ht.2) hρ).ne' he''
  have hT:LandedPath (U\{z}) x z (join g (fun t:ℝ=>z+(((1-t)*ρ:ℝ):ℂ))):=by
    have hC:=(G.refl_class.cat (Lnd.refl hRadL.1 hRadL.2.1)
      (G.2.2.2.trans hRadL.2.2.1.symm)).left_path
    simpa only[join_zero,join_one,G.2.2.1,hRadL.2.2.2] using hC
  have hOnly:=actual_B10_ordinary_collar_sole_prefix T M hc n i hs hCollar
  exact actual_transported_one_mark_disk_class D (hKU hZK) (Homeomorph.refl ℂ)
    (by simpa[U,z] using hOnly) (by simpa using hT) (by simpa using H)

end GeneralMultibrot.ActualNormalizedFilledEnd
