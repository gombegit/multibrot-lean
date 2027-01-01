/- Closed angle limits preserve membership in the closure of every true finite
slit puzzle component containing the entire compact landing set. No boundary
extension of the external chart and no singleton ray impression is used. -/
module
public import GeneralMultibrot.ActualPuzzleClosureRay
public import GeneralMultibrot.ActualJordanPuzzleHighRay
public import GeneralMultibrot.ActualHybridAccessSeparation

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualHybridAccessSeparation
namespace GeneralMultibrot.ActualPrimitiveClosedAnglePuzzleLanding
set_option maxHeartbeats 2000000

theorem actual_closed_angles_in_true_puzzle_closure {d:ℕ}(hd:2≤d){c x u b:ℂ}
    (hc:c∈multibrotSet d) {S K A:Set ℂ} (hS:∀v∈S,‖v‖=1)
    (hSK:∀v∈S,∃z∈K,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 z))
    (hA:A.Finite)(hUnit:∀v∈A,‖v‖=1)
    (hL:∀v∈A,∃z:ℂ,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 z))
    {H:ℝ}(hH:0<H)(hK:K⊆connectedComponentIn (puzzleRegion hd c A H) x)
    (hu:u∈closure S)(hLand:Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 b)):
    b∈closure (connectedComponentIn (puzzleRegion hd c A H) x):=by
  let χ:=fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2
  let P:=puzzleRegion hd c A H
  let W:=connectedComponentIn P x
  have hPo:IsOpen P:=(actual_puzzle_region_open_bounded hd hc hA hUnit hL H).1
  have hWo:IsOpen W:=hPo.connectedComponentIn
  have hWP:W⊆P:=connectedComponentIn_subset _ _
  have hSeg:∀v∈S,∀t∈Ioo 0 H,rayPt χ c v t∈W:=by
    intro v hv
    obtain ⟨z,hz,hzL⟩:=hSK v hv
    have hzW:z∈W:=hK hz
    have hvA:v∉A:=fun hvA=>(hWP hzW).2 ⟨v,hvA,Or.inr hzL⟩
    have hPath:MapsTo (rayPt χ c v) (Ioo 0 H) P:=by
      intro t ht
      refine ⟨?_,?_⟩
      · change greenPotential d c (rayPt χ c v t)<H
        rw [ray_green hd (globalChart d hd) hc (hS v hv) ht.1]
        exact ht.2
      · rintro ⟨w,hw,⟨s,hs,hEq⟩|hland⟩
        · have hh:=congrArg (actualExternalPhase hd c) hEq
          rw [actualExternalPhase_ray hd hc (hUnit w hw) hs,
            actualExternalPhase_ray hd hc (hS v hv) ht.1] at hh
          exact hvA (hh ▸ hw)
        · exact ray_not_mem_filledJulia hd (globalChart d hd) hc (hS v hv) ht.1
            ((isClosed_filledJuliaSet hd c).frontier_subset
              (landing_mem_boundary hd (globalChart d hd) hc (hUnit w hw) hland))
    have hn:∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 H ∧ rayPt χ c v s∈W:=
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hH)).and (hzL.eventually (hWo.mem_nhds hzW))
    obtain ⟨s,hs,hsW⟩:=hn.exists
    let B:=rayPt χ c v '' Ioo 0 H
    have hB:IsPreconnected B:=isPreconnected_Ioo.image _
      ((continuousOn_ray hd (globalChart d hd) hc (hS v hv)).mono (fun _ ht=>ht.1))
    have hBW:B⊆W:=by
      rw [show W=connectedComponentIn P (rayPt χ c v s) from connectedComponentIn_eq hsW]
      exact hB.subset_connectedComponentIn ⟨s,hs,rfl⟩ (image_subset_iff.2 hPath)
    exact fun t ht=>hBW ⟨t,ht,rfl⟩
  have hu1:‖u‖=1:=closure_minimal (show S⊆{v:ℂ|‖v‖=1} from hS)
    (isClosed_eq continuous_norm continuous_const) hu
  have hNear:∀t∈Ioo 0 H,rayPt χ c u t∈closure W:=by
    intro t ht
    obtain ⟨v,hv,hvL⟩:=mem_closure_iff_seq_limit.1 hu
    let g:ℂ→ℂ:=fun w=>(Real.exp t:ℂ)*w
    have hg:Continuous g:=continuous_const.mul continuous_id
    have hOuter (w:ℂ)(hw:‖w‖=1):1<‖g w‖:=by
      simp only [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t),hw,mul_one]
      exact Real.one_lt_exp_iff.2 ht.1
    have hG: Tendsto (fun n=>g (v n)) atTop (𝓝 (g u)):=hg.continuousAt.tendsto.comp hvL
    have hGC:Tendsto (globalChi d hd c) (𝓝 (g u)) (𝓝 (globalChi d hd c (g u))):=
      ((chi_continuous_on_exterior hd hc).continuousAt
        (isOpen_lt continuous_const continuous_norm |>.mem_nhds (hOuter u hu1))).tendsto
    exact isClosed_closure.mem_of_tendsto (hGC.comp hG)
      (Eventually.of_forall fun n=>subset_closure (hSeg (v n) (hv n) t ht))
  exact isClosed_closure.mem_of_tendsto hLand
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hH)).mono fun t ht=>hNear t ht)

/-- A family of genuine finite-ray pieces separating the compact landing set
from each point outside it suffices for the weaker periodic endpoint
membership theorem, with no assertion that arbitrary impressions are singleton. -/
theorem actual_closed_angles_landing_in_separated_set {d:ℕ}(hd:2≤d){c u b:ℂ}
    (hc:c∈multibrotSet d) {S K:Set ℂ} (hS:∀v∈S,‖v‖=1)
    (hSK:∀v∈S,∃z∈K,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 z))
    (hSep:∀z∉K,∃(A:Set ℂ)(x:ℂ)(H:ℝ),A.Finite∧
      (∀v∈A,‖v‖=1)∧(∀v∈A,∃a:ℂ,Tendsto
        (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 a))∧
      0<H∧K⊆connectedComponentIn (puzzleRegion hd c A H) x∧
      z∉closure (connectedComponentIn (puzzleRegion hd c A H) x))
    (hu:u∈closure S)(hLand:Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 b)):b∈K:=by
  by_contra hb
  obtain ⟨A,x,H,hA,hU,hL,hH,hK,hbW⟩:=hSep b hb
  exact hbW (actual_closed_angles_in_true_puzzle_closure hd hc hS hSK hA hU hL hH hK hu hLand)

end GeneralMultibrot.ActualPrimitiveClosedAnglePuzzleLanding
