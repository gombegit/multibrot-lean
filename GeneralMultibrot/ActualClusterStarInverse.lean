/- True inverse branches of a stabilized periodic-vertex cluster.
The inverse is constructed from the actual unbranched polynomial
preimage. Retained ray predecessors are periodic by their exact phase
and belong to the same deeper cluster by stabilization. -/
module
public import GeneralMultibrot.ActualClusterStar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualClusterStar GeneralMultibrot.ActualFixedStarInverse
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPuzzleHeightIndependence
namespace GeneralMultibrot.ActualClusterStarInverse
set_option maxHeartbeats 2500000

def StableDepth {d:ℕ}(hd:2≤d)(c:ℂ)(Q:ℕ)(R:ℝ)(n:ℕ):Prop:=
  ∀k≥n,∀b∈markedVertices d hd c Q,∀y∈markedVertices d hd c Q,
    y∈clusterStar hd c Q R k b↔∀m:ℕ,y∈clusterStar hd c Q R m b

theorem stable_cluster_forward {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b y:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q)(hy:y∈markedVertices d hd c Q){R:ℝ}(hR:0<R)(n:ℕ)
    (hS:StableDepth hd c Q R n)(h:y∈clusterStar hd c Q R n b):
    criticalIter d c y∈clusterStar hd c Q R n (criticalIter d c b):=by
  exact clusterStar_forward hd hQ hc hb hR n ((hS n le_rfl b hb y hy).1 h (n+1))

theorem stable_cluster_iterate {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b y:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q)(hy:y∈markedVertices d hd c Q){R:ℝ}(hR:0<R)(n:ℕ)
    (hS:StableDepth hd c Q R n)(h:y∈clusterStar hd c Q R n b)(k:ℕ):
    (criticalIter d c)^[k] y∈clusterStar hd c Q R n ((criticalIter d c)^[k] b):=by
  induction k with
  | zero=>simpa using h
  | succ k ih=>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact stable_cluster_forward hd hQ hc ((vertices_forward hd hQ hc).iterate k hb)
      ((vertices_forward hd hQ hc).iterate k hy) hR n hS ih

theorem stable_periodic_predecessor {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b y:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q)(hy:y∈markedVertices d hd c Q){R:ℝ}(hR:0<R)(n:ℕ)
    (hS:StableDepth hd c Q R n)(h:y∈clusterStar hd c Q R n (criticalIter d c b)):
    (criticalIter d c)^[Q-1] y∈clusterStar hd c Q R (n+1) b:=by
  have hT:=stable_cluster_iterate hd hQ hc (vertices_forward hd hQ hc hb) hy hR n hS h (Q-1)
  rw [←iterate_succ_apply,show (Q-1).succ=Q by omega,show ((criticalIter d c)^[Q]) b=b from
    (vertex_periodic hd hQ hc.1 hb).2] at hT
  exact (hS n le_rfl b hb _ ((vertices_forward hd hQ hc).iterate (Q-1) hy)).1 hT (n+1)

theorem retained_segment_in_cluster {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b y u:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(n:ℕ)(hu:u∈dividingPhases d hd c Q)(hy:u∈actualLandedPhases d hd c y)
    (hyS:y∈clusterStar hd c Q R n b){t:ℝ}(ht:0<t)(hHeight:t<R/(d:ℝ)^n):
    {y}∪rayPt (fun p=>globalChi d hd p.1 p.2) c u '' Ioc 0 t⊆clusterStar hd c Q R n b:=by
  have hPre:=fixedRay_segment_preconnected hd hc.1 hy ht
  have hSub:({y}∪rayPt (fun p=>globalChi d hd p.1 p.2) c u '' Ioc 0 t)⊆clusterRegion hd c Q R n:=by
    rintro _ (h|⟨s,hs,rfl⟩)
    · exact (mem_singleton_iff.1 h).symm ▸ connectedComponentIn_subset _ _ hyS
    · refine ⟨?_,?_⟩
      · change greenPotential d c (rayPt (fun p=>globalChi d hd p.1 p.2) c u s)<R/(d:ℝ)^n
        rw [ray_green hd (globalChart d hd) hc.1 hy.1 hs.1]
        exact hs.2.trans_lt hHeight
      · rintro ⟨v,hv,⟨p,hp,he⟩|hLand⟩
        · have heP:=congrArg (actualExternalPhase hd c) he
          rw [actualExternalPhase_ray hd hc.1 hv.1.1 hp,actualExternalPhase_ray hd hc.1 hy.1 hs.1] at heP
          exact hv.2 (heP.symm ▸ hu)
        · have hK:= (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc.1 hv.1.1 hLand)
          exact ray_not_mem_filledJulia hd (globalChart d hd) hc.1 hy.1 hs.1 hK
  rw [clusterStar,connectedComponentIn_eq hyS]
  exact hPre.subset_connectedComponentIn (Or.inl rfl) hSub

theorem cluster_contains_ray_landing {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b y u:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(n:ℕ)(hu:u∈dividingPhases d hd c Q)(hy:u∈actualLandedPhases d hd c y)
    {t:ℝ}(ht:0<t)(hRay:rayPt (fun p=>globalChi d hd p.1 p.2) c u t∈clusterStar hd c Q R n b):
    y∈clusterStar hd c Q R n b:=by
  have hyReg:y∈clusterRegion hd c Q R n:=vertex_mem_clusterRegion hd hQ hc ⟨u,hu,hy⟩
    (by
      have h:(0:ℝ)<R/(d:ℝ)^n:=(greenPotential_nonneg d hd c _).trans_lt (connectedComponentIn_subset _ _ hRay).1
      by_contra! hr
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hr (by positivity))) h) n
  have hHeight:t<R/(d:ℝ)^n:=by
    have h:= (connectedComponentIn_subset _ _ hRay).1
    change greenPotential d c (rayPt (fun p=>globalChi d hd p.1 p.2) c u t)<R/(d:ℝ)^n at h
    rwa [ray_green hd (globalChart d hd) hc.1 hy.1 ht] at h
  have hyS:y∈clusterStar hd c Q R n y:=mem_connectedComponentIn hyReg
  have hSegment:=retained_segment_in_cluster hd hQ hc n hu hy hyS ht hHeight
  have hRayY:=hSegment (Or.inr ⟨t,⟨ht,le_rfl⟩,rfl⟩)
  rw [clusterStar,connectedComponentIn_eq hRay,←connectedComponentIn_eq hRayY]
  exact hyS

theorem actual_cluster_inverse_step {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q){R:ℝ}(hR:0<R)(n:ℕ)(hS:StableDepth hd c Q R n)
    (hEscape:c∉clusterStar hd c Q R n (criticalIter d c b)):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G (clusterStar hd c Q R n (criticalIter d c b))∧
      (∀w∈clusterStar hd c Q R n (criticalIter d c b),criticalIter d c (G w)=w)∧
      G (criticalIter d c b)=b∧
      MapsTo G (clusterStar hd c Q R n (criticalIter d c b)) (clusterStar hd c Q R n b)∧
      ∀w∈clusterStar hd c Q R (n+1) b,G (criticalIter d c w)=w:=by
  classical
  let F:=criticalIter d c
  let A:=dividingPhases d hd c Q
  let V:=clusterStar hd c Q R n (F b)
  let U:=connectedComponentIn (F ⁻¹' V) b
  obtain ⟨hbV,hVo,hVc,hVb,hVf⟩:=clusterStar_props hd hQ hc (vertices_forward hd hQ hc hb) hR n
  have hB:BijOn F U V:=noncritical_component_bijective hd c hVo hVc hVb hVf hEscape hbV
  have hFd:Differentiable ℂ F:=by simpa only [F,iterate_one] using (show Differentiable ℂ ((criticalIter d c)^[1]) from iterate_holo d c 1)
  have hUo:IsOpen U:=(hVo.preimage hFd.continuous).connectedComponentIn
  let G:=invFunOn F U
  have hGh:DifferentiableOn ℂ G V:=by
    have h:=DifferentiableOn.invFunOn hFd.differentiableOn hUo hB.injOn
    rwa [hB.image_eq] at h
  have hInv:=hB.invOn_invFunOn
  have hbU:b∈U:=mem_connectedComponentIn hbV
  have hGb:G (F b)=b:=hInv.1 hbU
  have hGU:MapsTo G V U:=(hB.symm hInv.symm).mapsTo
  have hGLeft:∀w∈V,F (G w)=w:=hInv.2
  have hStep:clusterStar hd c Q R (n+1) b⊆U:=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (clusterStar_props hd hQ hc hb hR (n+1)).1 (clusterStar_forward hd hQ hc hb hR n)
  have hPred(y:ℂ)(hy:y∈markedVertices d hd c Q)(hyV:y∈V):G y=F^[Q-1] y:=by
    have hY:=stable_periodic_predecessor hd hQ hc hb hy hR n hS hyV
    have hYF:F (F^[Q-1] y)=y:=by
      rw [(iterate_succ_apply' F (Q-1) y).symm,show (Q-1).succ=Q by omega]
      exact (vertex_periodic hd hQ hc.1 hy).2
    exact hB.injOn (hGU hyV) (hStep hY) ((hGLeft y hyV).trans hYF.symm)
  refine ⟨G,hGh,hGLeft,hGb,?_,fun w hw=>hInv.1 (hStep hw)⟩
  have hGRegion:G '' V⊆clusterRegion hd c Q R n:=by
    rintro _ ⟨w,hw,rfl⟩
    have hVR:=connectedComponentIn_subset _ _ hw
    have hGHeight:greenPotential d c (G w)<R/(d:ℝ)^n:=by
      have h:greenPotential d c w<R/(d:ℝ)^n:=hVR.1
      rw [←hGLeft w hw] at h
      change greenPotential d c (criticalIter d c (G w))<R/(d:ℝ)^n at h
      rw [greenPotential_step d hd] at h
      have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
      exact lt_of_le_of_lt (le_mul_of_one_le_left (greenPotential_nonneg d hd c _) hdR) h
    refine ⟨hGHeight,?_⟩
    rintro ⟨u,hu,⟨t,ht,he⟩|hLand⟩
    · have huN:‖u‖=1:=hu.1.1
      have hvN:‖u^d‖=1:=by simp [norm_pow,huN]
      have hvP:u^d∈pulledPhases d n A:=by
        refine ⟨hvN,?_⟩
        change (u^d)^(d^n)∈A
        simpa only [←pow_mul,Nat.mul_comm] using dividing_forward hd hQ hc hu.1.2
      have hdt:0<(d:ℝ)*t:=by positivity
      have hwRay:rayPt (fun p=>globalChi d hd p.1 p.2) c (u^d) ((d:ℝ)*t)=w:=by
        rw [←map_ray hd (globalChart d hd) hc.1 huN ht,he]
        exact hGLeft w hw
      by_cases hvA:u^d∈A
      · obtain ⟨hPeriod,y,hy,hNon⟩:=hvA
        have hvA:u^d∈A:=⟨hPeriod,y,hy,hNon⟩
        have hyA:y∈markedVertices d hd c Q:=⟨u^d,hvA,hy⟩
        have hyV:y∈V:=cluster_contains_ray_landing hd hQ hc n hvA hy hdt (hwRay.symm ▸ hw)
        let v:ℂ:=(u^d)^(d^(Q-1))
        let z:ℂ:=F^[Q-1] y
        have hv:v∈A:=by
          change (u^d)^(d^(Q-1))∈A
          induction Q-1 with
          | zero=>simpa using hvA
          | succ k ih=>rw [pow_succ,pow_mul];exact dividing_forward hd hQ hc ih
        have hvL:v∈actualLandedPhases d hd c z:=⟨by simp [v,norm_pow,hvN],
          image_ray_lands hd (globalChart d hd) hc.1 hvN (Q-1) hy.2⟩
        have hvEq:v^d=u^d:=by
          change ((u^d)^(d^(Q-1)))^d=u^d
          rw [←pow_mul,←pow_succ,show Q-1+1=Q by omega]
          simpa using hPeriod.2
        have hzStar:z∈clusterStar hd c Q R (n+1) b:=stable_periodic_predecessor hd hQ hc hb hyA hR n hS hyV
        have htH:(d:ℝ)*t<R/(d:ℝ)^n:=by
          have h:greenPotential d c w<R/(d:ℝ)^n:=hVR.1
          rwa [←hwRay,ray_green hd (globalChart d hd) hc.1 hvN hdt] at h
        have htH':t<R/(d:ℝ)^(n+1):=by
          rw [pow_succ,←div_div,lt_div_iff₀ (by positivity:(0:ℝ)<d)]
          simpa [mul_comm] using htH
        have hzU:rayPt (fun p=>globalChi d hd p.1 p.2) c v t∈U:=
          hStep (retained_segment_in_cluster hd hQ hc (n+1) hv hvL hzStar ht htH' (Or.inr ⟨t,⟨ht,le_rfl⟩,rfl⟩))
        have heG:G w=rayPt (fun p=>globalChi d hd p.1 p.2) c v t:=hB.injOn (hGU hw) hzU (by
          rw [hGLeft w hw]
          change w=criticalIter d c (rayPt (fun p=>globalChi d hd p.1 p.2) c v t)
          rw [map_ray hd (globalChart d hd) hc.1 hvL.1 ht,hvEq,hwRay])
        have heU:=congrArg (actualExternalPhase hd c) (he.trans heG)
        rw [actualExternalPhase_ray hd hc.1 huN ht,actualExternalPhase_ray hd hc.1 hvL.1 ht] at heU
        exact hu.2 (heU.symm ▸ hv)
      · exact hVR.2 ⟨u^d,⟨hvP,hvA⟩,Or.inl ⟨(d:ℝ)*t,hdt,hwRay⟩⟩
    · have huN:‖u‖=1:=hu.1.1
      have hvN:‖u^d‖=1:=by simp [norm_pow,huN]
      have hvP:u^d∈pulledPhases d n A:=by
        refine ⟨hvN,?_⟩
        change (u^d)^(d^n)∈A
        simpa only [←pow_mul,Nat.mul_comm] using dividing_forward hd hQ hc hu.1.2
      have hwL:=image_ray_lands hd (globalChart d hd) hc.1 huN 1 hLand
      rw [pow_one,orbitPoint,iterate_one] at hwL
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^d)) (𝓝[>]0) (𝓝 (F (G w))) at hwL
      rw [hGLeft w hw] at hwL
      by_cases hvA:u^d∈A
      · have hwA:w∈markedVertices d hd c Q:=⟨u^d,hvA,⟨hvN,hwL⟩⟩
        have hzA:F^[Q-1] w∈markedVertices d hd c Q:=(vertices_forward hd hQ hc).iterate (Q-1) hwA
        have he:=hPred w hwA hw
        rw [he] at hLand
        exact hu.2 (vertex_full hd hQ hc hzA ⟨huN,hLand⟩)
      · exact hVR.2 ⟨u^d,⟨hvP,hvA⟩,Or.inr hwL⟩
  have hGc:IsPreconnected (G '' V):=hVc.image _ hGh.continuousOn
  have hbG:b∈G '' V:=⟨F b,hbV,hGb⟩
  exact fun w hw=>hGc.subset_connectedComponentIn hbG hGRegion (mem_image_of_mem _ hw)

end GeneralMultibrot.ActualClusterStarInverse
