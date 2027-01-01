/- Whole actual stabilized periodic cluster stars shrink under
absolute nonreturn, by genuine inverse branches and Schwarz's
strict lemma. The retained full set of marked periodic vertices
makes boundary exhaustion noncircular. -/
module
public import GeneralMultibrot.ActualClusterReturn
public import GeneralMultibrot.ActualFixedStarShrinks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualClusterStar GeneralMultibrot.ActualClusterStarInverse
open GeneralMultibrot.ActualClusterReturn GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFixedStarShrinks
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualClusterStarShrinks
set_option maxHeartbeats 4000000

lemma closedCluster_inverse_id {d Q:ℕ}(hd:2≤d){c b:ℂ}{R:ℝ}(n:ℕ){G:ℂ→ℂ}
    (hVo:IsOpen (clusterStar hd c Q R n b))
    (hGh:DifferentiableOn ℂ G (clusterStar hd c Q R n b))
    (hId:∀w∈clusterStar hd c Q R (n+Q) b,G (((criticalIter d c)^[Q]) w)=w)
    {z:ℂ}(hz:z∈closure (clusterStar hd c Q R (n+Q) b))
    (hzF:((criticalIter d c)^[Q]) z∈clusterStar hd c Q R n b):
    G (((criticalIter d c)^[Q]) z)=z:=by
  let F:= (criticalIter d c)^[Q]
  have hC:ContinuousAt (G∘F) z:=(hGh.continuousOn.continuousAt (hVo.mem_nhds hzF)).comp (return_continuous d c Q).continuousAt
  letI : NeBot (𝓝[clusterStar hd c Q R (n+Q) b] z):=mem_closure_iff_nhdsWithin_neBot.1 hz
  have hE:(G∘F)=ᶠ[𝓝[clusterStar hd c Q R (n+Q) b] z] id:=
    Eventually.mono self_mem_nhdsWithin (fun w hw=>hId w hw)
  exact tendsto_nhds_unique (hC.tendsto.mono_left nhdsWithin_le_nhds)
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr' hE.symm)

theorem actual_cluster_intersection_singleton {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q){R:ℝ}(hR:0<R)
    (hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉multiPiece hd c Q R N 0):
    (⋂m:ℕ,closure (clusterStar hd c Q R m b))={b}:=by
  let E:=⋂m:ℕ,closure (clusterStar hd c Q R m b)
  let F:ℂ→ℂ:=(criticalIter d c)^[Q]
  let A:=dividingPhases d hd c Q
  obtain ⟨M,hM⟩:=cluster_vertices_stabilize hd hQ hc hR
  let J:=M+N+Q+1
  let n:=Q*J
  have hn:J≤n:=by dsimp[n];calc _=1*J:=by simp
                                         _≤Q*J:=Nat.mul_le_mul_right _ (by omega)
  have hnM:M≤n:=by dsimp[J] at hn;omega
  have hnN:N+Q≤n:=by dsimp[J] at hn;omega
  have hStable:StableDepth hd c Q R n:=fun k hk=>hM k (hnM.trans hk)
  have hEscape(y:ℂ)(hy:y∈markedVertices d hd c Q):c∉clusterStar hd c Q R n y:=
    fun h=>clusterStar_value_escape hd hQ hc hy hR hNo (clusterStar_antitone hd hQ hc hR hnN h)
  have hB:=vertex_periodic hd hQ hc.1 hb
  have hFix:F b=b:=hB.2
  obtain ⟨G,hGh,hGLeft,hGb,hGmap,hId⟩:=actual_cluster_inverse_iterate hd hQ hc hb hR n hStable hEscape Q
  rw [show ((criticalIter d c)^[Q]) b=b from hB.2] at hGh hGLeft hGb hGmap
  let V:=clusterStar hd c Q R n b
  have hF:Continuous F:=return_continuous d c Q
  have hbE:b∈E:=mem_iInter.2 (fun m=>subset_closure (clusterStar_props hd hQ hc hb hR m).1)
  have hMap(m:ℕ):MapsTo F (clusterStar hd c Q R (m+Q) b) (clusterStar hd c Q R m b):=by
    have h:=cluster_map_iterate hd hQ hc hb hR m Q
    simpa only [hFix,F] using h
  have hFE:MapsTo F E E:=fun z hz=>mem_iInter.2 (fun m=>map_mem_closure hF (mem_iInter.1 hz (m+Q)) (hMap m))
  have hEK:E⊆filledJuliaSet d c:=by
    intro z hz
    have hBound(m:ℕ):greenPotential d c z≤R/(d:ℝ)^m:=by
      apply closure_minimal (s:=clusterStar hd c Q R m b) (t:={w:ℂ|greenPotential d c w≤R/(d:ℝ)^m})
        ?_ (isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
        (mem_iInter.1 hz m)
      intro w hw
      have hh:greenPotential d c w<R/(d:ℝ)^m:=(connectedComponentIn_subset _ _ hw).1
      exact hh.le
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    have hT:Tendsto (fun m:ℕ=>R/(d:ℝ)^m) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hdR)
    exact (mem_filledJuliaSet_iff_green hd).2 (le_antisymm (ge_of_tendsto' hT hBound) (greenPotential_nonneg d hd c z))
  obtain ⟨hbV,hVo,hVc,hVb,hVf⟩:=clusterStar_props hd hQ hc hb hR n
  have hUniquePre(y:ℂ)(hy:y∈E)(hfy:F y=b):y=b:=by
    have hyF:F y∈V:=hfy.symm ▸ hbV
    have h:=closedCluster_inverse_id hd n hVo hGh hId (mem_iInter.1 hy (n+Q)) hyF
    change G (F y)=y at h
    rw [hfy,hGb] at h;exact h.symm
  have hPreAll(k:ℕ):∀y∈E,F^[k] y=b→y=b:=by
    induction k with
    | zero=>intro y hy he;exact he
    | succ k ih=>
      intro y hy he
      rw [iterate_succ_apply'] at he
      exact ih y hy (hUniquePre (F^[k] y) (hFE.iterate k hy) he)
  have hVsc:=actual_full_target_simplyConnected hVo hVc hVb hVf ⟨b,hbV⟩
  obtain ⟨D⟩:=actual_disk_coordinates hVo hVsc hVb hbV
  let g:ℂ→ℂ:=D.ψ∘G∘D.φ
  have hg:DifferentiableOn ℂ g (ball 0 1):=D.ψd.comp (hGh.comp D.φd D.φb.mapsTo) (hGmap.comp D.φb.mapsTo)
  have hgMap:MapsTo g (ball 0 1) (ball 0 1):=D.ψb.mapsTo.comp (hGmap.comp D.φb.mapsTo)
  have hg0:g 0=0:=by dsimp [g];rw [D.φ0,hGb,D.ψ0]
  have hFd:HasDerivAt F (cycleMultiplier d c b Q) b:=by
    simpa only [F,orbitPoint] using hasDerivAt_orbitPoint d c b Q
  have hGd:HasDerivAt G (deriv G b) b:=(hGh.differentiableAt (hVo.mem_nhds hbV)).hasDerivAt
  have hD1:cycleMultiplier d c b Q*deriv G b=1:=by
    have hF':HasDerivAt F (cycleMultiplier d c b Q) (G b):=by rw [hGb];exact hFd
    exact (hF'.comp b hGd).unique ((hasDerivAt_id b).congr_of_eventuallyEq
      ((hVo.eventually_mem hbV).mono fun w hw=>hGLeft w hw))
  have hGD:‖deriv G b‖<1:=by
    have hRep:=hc.2.1 b Q hB
    have hN:=congrArg norm hD1
    rw [norm_mul,norm_one] at hN
    by_contra! hle
    have :=mul_le_mul_of_nonneg_left hle (norm_nonneg (cycleMultiplier d c b Q))
    rw [mul_one,hN] at this
    linarith
  have hAφ:HasDerivAt D.φ (deriv D.φ 0) 0:=(D.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hAψ:HasDerivAt D.ψ (deriv D.ψ b) b:=(D.ψd.differentiableAt (hVo.mem_nhds hbV)).hasDerivAt
  have hD2:deriv D.ψ b*deriv D.φ 0=1:=by
    have hAψ':HasDerivAt D.ψ (deriv D.ψ b) (D.φ 0):=by rw [D.φ0];exact hAψ
    exact (hAψ'.comp 0 hAφ).unique ((hasDerivAt_id 0).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono fun w hw=>D.right w hw))
  have hDg:deriv g 0=deriv G b:=by
    have hGd':HasDerivAt G (deriv G b) (D.φ 0):=by rw [D.φ0];exact hGd
    have hAψ':HasDerivAt D.ψ (deriv D.ψ b) (G (D.φ 0)):=by rw [D.φ0,hGb];exact hAψ
    have hD:=hAψ'.comp 0 (hGd'.comp 0 hAφ)
    change deriv g 0=deriv G b
    rw [hD.deriv]
    calc
      _=(deriv D.ψ b*deriv D.φ 0)*deriv G b:=by ring
      _=deriv G b:=by rw [hD2,one_mul]
  have hgD:‖deriv g 0‖<1:=hDg.symm ▸ hGD
  have hVertexEq(y:ℂ)(hy:y∈E)(hyV:y∈markedVertices d hd c Q):y=b:=by
    have hVert(k:ℕ):y∈clusterStar hd c Q R k b:=by
      have hyCl:=mem_iInter.1 hy k
      have hyReg:=vertex_mem_clusterRegion hd hQ hc hyV hR k
      obtain ⟨w,hwY,hwB⟩:=mem_closure_iff.1 hyCl _
        (clusterRegion_open_bounded hd hQ hc.1 R k).1.connectedComponentIn (mem_connectedComponentIn hyReg)
      change y∈connectedComponentIn (clusterRegion hd c Q R k) b
      rw [connectedComponentIn_eq hwB,←connectedComponentIn_eq hwY]
      exact mem_connectedComponentIn hyReg
    have hyG:G y=y:=by
      have h:=hId y (hVert (n+Q))
      change G (F y)=y at h
      rwa [show F y=y from (vertex_periodic hd hQ hc.1 hyV).2] at h
    by_contra hne
    have hyψ:D.ψ y≠0:=fun he=>hne (by rw [←D.left y (hVert n),he,D.φ0])
    have hStrict:=disk_schwarz_strict hg hgMap hg0 hgD (D.ψb.mapsTo (hVert n)) hyψ
    change ‖D.ψ (G (D.φ (D.ψ y)))‖<‖D.ψ y‖ at hStrict
    rw [D.left y (hVert n),hyG] at hStrict
    exact (lt_irrefl _) hStrict
  have hES:E⊆V:=by
    intro z hz
    have hzV: z∈closure V:=mem_iInter.1 hz n
    have hzK:=hEK hz
    have hzHeight:greenPotential d c z<R/(d:ℝ)^n:=by rw [greenPotential_zero_of_mem_filled hd hzK];positivity
    have hNotCut:z∉completeRaySet hd c (pulledPhases d n A\A):=by
      rintro ⟨u,hu,⟨t,ht,he⟩|hLand⟩
      · exact ray_not_mem_filledJulia hd (globalChart d hd) hc.1 hu.1.1 ht (he.symm ▸ hzK)
      · have hL:=image_ray_lands hd (globalChart d hd) hc.1 hu.1.1 n hLand
        have hZ:(criticalIter d c)^[n] z∈markedVertices d hd c Q:=⟨u^(d^n),hu.1.2,⟨by simp [norm_pow,hu.1.1],hL⟩⟩
        have he:F^[J] z=(criticalIter d c)^[n] z:=by rw [show F=(criticalIter d c)^[Q] from rfl,iterate_mul]
        have hFZ:F^[J] z∈markedVertices d hd c Q:=by rw [he];exact hZ
        have hY:F^[J] z=b:=hVertexEq _ (hFE.iterate J hz) hFZ
        have hzb:=hPreAll J z hz hY
        exact hu.2 (vertex_full hd hQ hc hb ⟨hu.1.1,hzb ▸ hLand⟩)
    have hzR:z∈clusterRegion hd c Q R n:=⟨hzHeight,hNotCut⟩
    obtain ⟨w,hwz,hwV⟩:=mem_closure_iff.1 hzV _ (clusterRegion_open_bounded hd hQ hc.1 R n).1.connectedComponentIn (mem_connectedComponentIn hzR)
    change z∈connectedComponentIn (clusterRegion hd c Q R n) b
    rw [connectedComponentIn_eq hwV,←connectedComponentIn_eq hwz]
    exact mem_connectedComponentIn hzR
  have hEc:IsCompact E:=((clusterStar_props hd hQ hc hb hR 0).2.2.2.1.isCompact_closure).of_isClosed_subset
    (isClosed_iInter fun _=>isClosed_closure) (iInter_subset _ 0)
  obtain ⟨x,hx,hMax⟩:=hEc.exists_isMaxOn ⟨b,hbE⟩ (f:=fun y=>‖D.ψ y‖) (D.ψd.continuousOn.mono hES).norm
  have hFx:=hFE hx
  have hInv:G (F x)=x:=closedCluster_inverse_id hd n hVo hGh hId (mem_iInter.1 hx (n+Q)) (hES hFx)
  have hFixFx:F x=b:=by
    by_contra hne
    have hψ:D.ψ (F x)≠0:=fun he=>hne (by rw [←D.left (F x) (hES hFx),he,D.φ0])
    have hStrict:=disk_schwarz_strict hg hgMap hg0 hgD (D.ψb.mapsTo (hES hFx)) hψ
    change ‖D.ψ (G (D.φ (D.ψ (F x))))‖<‖D.ψ (F x)‖ at hStrict
    rw [D.left (F x) (hES hFx),hInv] at hStrict
    exact not_lt_of_ge (hMax hFx) hStrict
  have hxEq:x=b:=hUniquePre x hx hFixFx
  change E={b}
  apply subset_antisymm ?_ (singleton_subset_iff.2 hbE)
  intro w hw
  have hh:‖D.ψ w‖≤‖D.ψ x‖:=hMax hw
  rw [hxEq,D.ψ0,norm_zero,norm_le_zero_iff] at hh
  exact mem_singleton_iff.2 (by rw [←D.left w (hES hw),hh,D.φ0])

theorem actual_clusterStar_shrinks {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q){R:ℝ}(hR:0<R)
    (hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉multiPiece hd c Q R N 0)
    {O:Set ℂ}(hO:O∈𝓝 b):
    ∃N':ℕ,∀m≥N',closure (clusterStar hd c Q R m b)⊆O:=by
  obtain ⟨U,hU,hUo,hbU⟩:=_root_.mem_nhds_iff.1 hO
  have hAnti:Antitone (fun m:ℕ=>closure (clusterStar hd c Q R m b)):=
    fun _ _ h=>closure_mono (clusterStar_antitone hd hQ hc hR h)
  have hComp:∀m:ℕ,IsCompact (closure (clusterStar hd c Q R m b)):=
    fun m=>(clusterStar_props hd hQ hc hb hR m).2.2.2.1.isCompact_closure
  have hI:=actual_cluster_intersection_singleton hd hQ hc hb hR hNo
  obtain ⟨N',hN⟩:=exists_subset_nhds_of_isCompact' (V:=fun m=>closure (clusterStar hd c Q R m b))
    (Antitone.directed_ge hAnti) hComp (fun _=>isClosed_closure)
    (hUo.mem_nhdsSet.2 (by rw [hI];exact singleton_subset_iff.2 hbU))
  exact ⟨N',fun m hm=>(hAnti hm).trans (hN.trans hU)⟩

end GeneralMultibrot.ActualClusterStarShrinks
