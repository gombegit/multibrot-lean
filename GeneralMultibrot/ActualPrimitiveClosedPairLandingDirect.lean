/- Direct two-ray boundary transfer.  A landed ray whose endpoint is in
one component of the complement of a true ray pair remains in that component
at every positive height.  Fixed positive heights are continuous in the phase.
Closure of the component intersects the other part of the global filled set
only at the marked common landing point.  Thus no equipotential graph,
Slit-puzzle-to-compact-graph comparison, global impressions, or MLC enters. -/
module
public import GeneralMultibrot.ActualHybridAccessSeparation
public import GeneralMultibrot.ActualDynamicalRaySectors
public import GeneralMultibrot.ActualDynamicalBoettcher
public import GeneralMultibrot.ActualRayStripPullback
public import GeneralMultibrot.ActualPuzzleHeightIndependence
public import GeneralMultibrot.ActualCFreeGapPullback
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualPuzzleHeightIndependence GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualCFreeGapPullback
namespace GeneralMultibrot.ActualPrimitiveClosedPairLandingDirect

theorem actual_full_pair_same_side_iff {d:ℕ}(hd:2≤d){c x z w:ℂ}
    (hc:c∈multibrotSet d) {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 x))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 x))
    (hz:z∈filledJuliaSet d c)(hw:w∈filledJuliaSet d c)(hzx:z≠x)(hwx:w≠x):
    w∈connectedComponentIn (actualClosedRay hd c A x ∪ actualClosedRay hd c B x)ᶜ z↔
      (z∈gapSector hd c x A B↔w∈gapSector hd c x A B):=by
  let G:=actualClosedRay hd c A x ∪ actualClosedRay hd c B x
  let U:=gapSector hd c x A B
  let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  have hLine:=actual_closed_pair_line hd hc hA hB
  obtain ⟨_,_,hDis,hPart,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  have hzG:z∈Gᶜ:=fun h=>hzx (mem_singleton_iff.mp (hLine.2.subset ⟨hz,h⟩))
  have hwG:w∈Gᶜ:=fun h=>hwx (mem_singleton_iff.mp (hLine.2.subset ⟨hw,h⟩))
  have hW(v:ℂ)(hv:v∈Gᶜ):v∈W↔v∉U:=
    ⟨fun h hU=>disjoint_left.1 hDis hU h,
      fun h=>(show v∈U∨v∈W from hPart.symm.subset hv).resolve_left h⟩
  by_cases hzU:z∈U
  · have hEq:connectedComponentIn Gᶜ z=U:=(connectedComponentIn_eq hzU).symm
    change w∈connectedComponentIn Gᶜ z↔(z∈U↔w∈U)
    rw[hEq]
    simp[hzU]
  · have hzW:z∈W:=(hW z hzG).2 hzU
    have hEq:connectedComponentIn Gᶜ z=W:=(connectedComponentIn_eq hzW).symm
    change w∈connectedComponentIn Gᶜ z↔(z∈U↔w∈U)
    rw[hEq,hW w hwG]
    simp[hzU]


theorem actual_closed_pair_landing_from_phases {d:ℕ}(hd:2≤d){c x p u w:ℂ}
    (hc:c∈multibrotSet d) {A B:ℝ}
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 x))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 x))
    {S K:Set ℂ}
    (hS:∀v∈S,‖v‖=1)
    (hK:K⊆connectedComponentIn (actualClosedRay hd c A x ∪ actualClosedRay hd c B x)ᶜ p)
    (hSK:∀v∈S,∃z∈K,Tendsto
      (rayPt (fun q=>globalChi d hd q.1 q.2) c v) (𝓝[>]0) (𝓝 z))
    (hu:u∈closure S)
    (hw:Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c u) (𝓝[>]0) (𝓝 w))
    (hwx:w≠x) :
    w∈connectedComponentIn (actualClosedRay hd c A x ∪ actualClosedRay hd c B x)ᶜ p:=by
  let χ:=fun (q:ℂ × ℂ)=>globalChi d hd q.1 q.2
  let G:=actualClosedRay hd c A x ∪ actualClosedRay hd c B x
  let W:=connectedComponentIn Gᶜ p
  have hLine:=actual_closed_pair_line hd hc hA hB
  have hWo:IsOpen W:=hLine.1.isOpen_compl.connectedComponentIn
  have hWP:W⊆Gᶜ:=connectedComponentIn_subset _ _
  have hAL:Tendsto (rayPt χ c (stripExp (0,A))) (𝓝[>]0) (𝓝 x):=by
    simpa only[physicalStrip_as_ray] using hA
  have hBL:Tendsto (rayPt χ c (stripExp (0,B))) (𝓝[>]0) (𝓝 x):=by
    simpa only[physicalStrip_as_ray] using hB
  have hRay:∀v∈S,∀t>0,rayPt χ c v t∈W:=by
    intro v hv
    obtain ⟨z,hz,hzL⟩:=hSK v hv
    have hzW:z∈W:=hK hz
    have hzNe:z≠x:=by
      intro he
      have hxG:x∈G:=Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
      exact hWP hzW (he.symm ▸ hxG)
    have hvA:v≠stripExp (0,A):=fun he=>hzNe (tendsto_nhds_unique (he ▸ hzL) hAL)
    have hvB:v≠stripExp (0,B):=fun he=>hzNe (tendsto_nhds_unique (he ▸ hzL) hBL)
    have hMap:MapsTo (rayPt χ c v) (Ioi 0) Gᶜ:=by
      intro t ht
      intro hHit
      rcases hHit with h|h
      · rw[completed_closedRay_eq] at h
        rcases h with hEq|⟨s,hs,hEq⟩
        · exact ray_not_mem_filledJulia hd (globalChart d hd) hc (hS v hv) ht
            (hEq.symm ▸ ((isClosed_filledJuliaSet hd c).frontier_subset
              (landing_mem_boundary hd (globalChart d hd) hc
                (by rw[stripExp_norm];simp) hAL)))
        · have e:=congrArg (actualExternalPhase hd c) hEq
          rw[actualExternalPhase_ray hd hc (by rw[stripExp_norm];simp) hs,
            actualExternalPhase_ray hd hc (hS v hv) ht] at e
          exact hvA e.symm
      · rw[completed_closedRay_eq] at h
        rcases h with hEq|⟨s,hs,hEq⟩
        · exact ray_not_mem_filledJulia hd (globalChart d hd) hc (hS v hv) ht
            (hEq.symm ▸ ((isClosed_filledJuliaSet hd c).frontier_subset
              (landing_mem_boundary hd (globalChart d hd) hc
                (by rw[stripExp_norm];simp) hBL)))
        · have e:=congrArg (actualExternalPhase hd c) hEq
          rw[actualExternalPhase_ray hd hc (by rw[stripExp_norm];simp) hs,
            actualExternalPhase_ray hd hc (hS v hv) ht] at e
          exact hvB e.symm
    obtain ⟨s,hs,hsW⟩:=((eventually_mem_set.mpr (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>]0)).and
      (hzL.eventually (hWo.mem_nhds hzW))).exists
    let C:=rayPt χ c v '' Ioi 0
    have hC:IsPreconnected C:=isPreconnected_Ioi.image _
      (continuousOn_ray hd (globalChart d hd) hc (hS v hv))
    have hCW:C⊆W:=by
      rw[show W=connectedComponentIn Gᶜ (rayPt χ c v s) from connectedComponentIn_eq hsW]
      exact hC.subset_connectedComponentIn ⟨s,hs,rfl⟩ (image_subset_iff.2 hMap)
    exact fun t ht=>hCW ⟨t,ht,rfl⟩
  have hu1:‖u‖=1:=closure_minimal (show S⊆{v:ℂ|‖v‖=1} from hS)
    (isClosed_eq continuous_norm continuous_const) hu
  have hNear:∀t>0,rayPt χ c u t∈closure W:=by
    intro t ht
    obtain ⟨v,hv,hvL⟩:=mem_closure_iff_seq_limit.1 hu
    let g:ℂ→ℂ:=fun z=>(Real.exp t:ℂ)*z
    have hg:Continuous g:=continuous_const.mul continuous_id
    have hOuter:1<‖g u‖:=by
      simp only[g,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t),hu1,mul_one]
      exact Real.one_lt_exp_iff.2 ht
    have hG:Tendsto (fun n=>g (v n)) atTop (𝓝 (g u)):=hg.continuousAt.tendsto.comp hvL
    have hGC:Tendsto (globalChi d hd c) (𝓝 (g u)) (𝓝 (globalChi d hd c (g u))):=
      ((GeneralMultibrot.ActualHybridAccessSeparation.chi_continuous_on_exterior hd hc).continuousAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hOuter)).tendsto
    exact isClosed_closure.mem_of_tendsto (hGC.comp hG)
      (Eventually.of_forall fun n=>subset_closure (hRay (v n) (hv n) t ht))
  have hwC:w∈closure W:=isClosed_closure.mem_of_tendsto hw
    ((eventually_mem_set.mpr (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>]0)).mono fun t ht=>hNear t ht)
  have hwG:w∈filledJuliaSet d c:=(isClosed_filledJuliaSet hd c).frontier_subset
    (landing_mem_boundary hd (globalChart d hd) hc hu1 hw)
  rcases CutTopology.closure_comp hLine.1 p hwC with h|h
  · exact h
  · exact False.elim (hwx (mem_singleton_iff.mp (hLine.2.subset ⟨hwG,h⟩)))

end GeneralMultibrot.ActualPrimitiveClosedPairLandingDirect
