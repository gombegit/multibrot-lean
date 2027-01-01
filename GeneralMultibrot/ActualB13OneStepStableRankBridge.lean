/- SOURCE ONLY. One exact ranked bridge between successive
fixed terminal seeds, independent of the requested finite
postcritical horizon. At horizons no greater than the old
period, replacing that fixed old terminal by bridge+fixed
refined terminal preserves every corresponding actual
forward relative class. -/
module
public import GeneralMultibrot.ActualB13FixedTerminalParentOwnCollars
public import GeneralMultibrot.ActualB13FixedTerminalForwardClass
public import GeneralMultibrot.ActualB13OrderedFullPartialBridgeTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualCircleEnergySeparation (childPhase)
open GeneralMultibrot.ActualDynamicalBoettcher (globalChi)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.LittleReturnGeometry (littleFill)
open GeneralMultibrot.DynamicalRays (rayPt)
open GeneralMultibrot.ActualShortestPortraitSector (phase_lands_iterate)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 10000000

theorem actual_cap_chain_eq_on {a b:ℂ}{g h:ℕ→ℝ→ℂ}(ha:a=b)
    (n:ℕ)(he:∀k<n,EqOn (g k) (h k) I₁):
    EqOn (capChain a g n) (capChain b h n) I₁:=by
  induction n with
  | zero=>intro t ht;exact ha
  | succ n ih=>
    intro t ht
    change join (capChain a g n) (g n) t=join (capChain b h n) (h n) t
    simp only[ActualB13LandedPathClass.join]
    split_ifs with e
    · exact ih (fun k hk=>he k (by omega)) ⟨by linarith[ht.1],by linarith⟩
    · exact he n (by omega) ⟨by linarith,by linarith[ht.2]⟩

theorem actual_cap_chain_start (a:ℂ)(g:ℕ→ℝ→ℂ)(n:ℕ):capChain a g n 0=a:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change join (capChain a g n) (g n) 0=a;rw[join_zero,ih]

structure ActualRankBridgeMetadata {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(β:ℝ→ℂ) where
  Census:RawRankCensus hd c (T.p (n+2)) (T.cell (n+2)).y
    (T.cell (n+2)).A (T.cell (n+2)).B 1
    (criticalIter d c ''littleFill (T.L (n+2))) ((T.cell (n+2)).W ⟨0,T.p_pos (n+2)⟩)
  cyclic:∀j,Census.w j=Census.v (rankSuccessor hd j)
  k:Fin d
  α:ℝ
  alphaLand:α∈landingAngles d hd c (T.cell (n+3)).y
  alphaInside:Census.Uall k<α∧α<Census.Vall k
  bridgeEq:β=actual_rank_partial_bridge Census k (T.cell (n+3)).y α (1/(d:ℝ)^(T.p (n+2)))

theorem actual_one_step_fixed_rank_bridge
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    (n:ℕ)(hm:0<m){ϑ Emax:ℝ}
    (R:RetainedActualB10PinRectangle X (n+1) ϑ Emax)
    (hϑ:ϑ∈landingAngles d hd c (T.cell (n+3)).y)
    (G:∀n,FixedTerminalInParentOwnCollars V n):
    ∃β:ℝ→ℂ,
      (∃D:ActualRankBridgeMetadata T n β,phaseAngle D.α=phaseAngle ϑ)∧
      FullPath (positivePostcritical d c)ᶜ (T.cell (n+2)).y (T.cell (n+3)).y β∧
      ∀i:Fin (T.p (n+1)),
        FullPath (positivePostcritical d c)ᶜ
          ((criticalIter d c)^[i.val] (T.cell (n+2)).y)
          ((criticalIter d c)^[i.val] (T.cell (n+3)).y)
          ((criticalIter d c)^[i.val]∘β)∧
        ∀M≤T.p (n+1),Lnd (finitePostcritical d c M)ᶜ
          ((criticalIter d c)^[i.val]∘(G n).base.g)
          (join ((criticalIter d c)^[i.val]∘β) ((criticalIter d c)^[i.val]∘(G (n+1)).base.g)):=by
  let n':=n+1
  let P:=T.p (n'+1)
  let f:=criticalIter d c
  let a:=(T.cell (n'+1)).y
  let a':=(T.cell (n'+2)).y
  let s:ℝ:=1/(d:ℝ)^P
  have hs:0<s:=by positivity
  obtain ⟨Census,hCyc,k,hLU,hUV,hPhases⟩:=actual_retained_ranked_partial_bridge R hm hϑ
  let γ:=directPhysicalRankCap hd c (Census.v k) a' (Census.Uall k) R.base.α s
  let g:=fun l:ℕ=>if hl:l<d then directPhysicalRankCap hd c (Census.v ⟨l,hl⟩)
    (Census.w ⟨l,hl⟩) (Census.Uall ⟨l,hl⟩) (Census.Vall ⟨l,hl⟩) s else fun _=>a
  let β:=join (capChain a g k.val) γ
  obtain ⟨hPa,_⟩:=actual_next_state_anchor hd (T.qBound n').1 (T.yPeriod n')
    (T.L n') (T.L (n'+1)) (T.cell n') (T.cell (n'+1))
  obtain ⟨hPa',_⟩:=actual_next_state_anchor hd (T.qBound (n'+1)).1 (T.yPeriod (n'+1))
    (T.L (n'+1)) (T.L (n'+2)) (T.cell (n'+1)) (T.cell (n'+2))
  have hSafeEnd(i:ℕ):f^[i] a'∉positivePostcritical d c:=
    actual_preperiodic_forward_avoids_postcritical hc (T.p_pos (n'+1))
      (m:=0) (by simpa only[iterate_zero,id_eq] using! hPa'.periodic.2) i
  have hAngle:R.base.α∈landingAngles d hd c a':=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle R.base.α)) _ _
    rw[R.base.phase];exact hϑ
  have hγP:∀i:Fin (T.p n'),FullPath (positivePostcritical d c)ᶜ
      (f^[i.val] (Census.v k)) (f^[i.val] a') (f^[i.val]∘γ):=by
    intro i
    have hv:Census.v k∈{z|z∈f ''littleFill (T.L (n'+1))∧f^[P] z=a}:=Census.vFiber ▸ mem_range_self k
    have hSafeV:f^[i.val] (Census.v k)∉positivePostcritical d c:=
      actual_preperiodic_forward_avoids_postcritical hc (T.p_pos n') (m:=P)
        (by change f^[T.p n'] (f^[P] (Census.v k))=f^[P] (Census.v k); rw[hv.2]; exact hPa.periodic.2) i.val
    have H:=actual_direct_rank_cap_full_path hd hc.1 (phase_lands_iterate hd hc.1 (Census.vLand k) i.val)
      (phase_lands_iterate hd hc.1 hAngle i.val) (mul_pos (pow_pos (show (0:ℝ)<d by positivity) i.val) hs)
      (actual_positive_postcritical_in_filled hd hc.1) hSafeV (hSafeEnd _)
    have e:EqOn (f^[i.val]∘γ) (directPhysicalRankCap hd c (f^[i.val] (Census.v k))
        (f^[i.val] a') ((d:ℝ)^i.val*Census.Uall k) ((d:ℝ)^i.val*R.base.α) ((d:ℝ)^i.val*s)) I₁:=
      fun t ht=>actual_direct_physical_rank_cap_forward hd hc.1 hs i.val t ht
    exact ⟨H.1.congr e,fun t ht=>(e ht).symm ▸ H.2.1 ht,(e zI).trans H.2.2.1,(e oI).trans H.2.2.2⟩
  have hAll:∀i:Fin (T.p n'),
      FullPath (positivePostcritical d c)ᶜ (f^[i.val] a) (f^[i.val] a') (f^[i.val]∘β)∧
      ∀M≤T.p n',Lnd (finitePostcritical d c M)ᶜ (f^[i.val]∘(G n).base.g)
        (join (f^[i.val]∘β) (f^[i.val]∘(G (n+1)).base.g)):=by
    intro i
    let W:=V.W n' i
    let j₀:=zeroChild T n'
    obtain ⟨Caps,hAngles,hMarks,hFirst,hNearL,ζ,hζM,hζC,hζ0,hζLim,hPhysical,hSafePart,Gcross,
      _,_,_,_,_,hLow⟩:=hPhases i
    let r:=capChain 0 (rawCapPath Caps) k.val
    let δ:=f^[i.val]∘γ
    let x:=f^[i.val] a'
    have hx:x∈T.K (n'+1) (T.child n' i j₀):=by
      have h:=(actual_state_next_flowers hd (T.qBound (n'+1)).1 hc (T.yPeriod (n'+1))
        (show (0:ℝ)<1 by norm_num) (T.L (n'+1)) (T.L (n'+2)) (T.G (n'+1)) (T.G (n'+2))
        (T.cell (n'+1)) (T.cell (n'+2)) (T.nest (n'+1)) (T.child n' i j₀)).2.2.1
      simpa[x,a',j₀,zeroChild,Tower.child,childPhase] using h
    have hδ0:δ 0=W.Φ (Caps.u k):=by
      have h:=actual_relative_raw_cap_projected_exact hd (V.full n' i).data.B (V.full n' i).data.D₂ Caps k zI
      simpa[δ,γ,directPhysicalRankCap,physicalRankCap,Function.comp_apply,Caps.capStart,(hMarks k).1] using! h.symm
    have hδ1:δ 1=x:=(hγP i).2.2.2
    have hδL:Tendsto δ (𝓝[<]1) (𝓝 x):=by
      have hC:ContinuousWithinAt δ I₁ 1:=(hγP i).1 1 oI
      have hT:Tendsto δ (𝓝[I₁] (1:ℝ)) (𝓝 (δ 1)):=hC
      have hsub:𝓝[<] (1:ℝ)≤𝓝[I₁] (1:ℝ):=le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1))).mono fun _ ht=>⟨ht.1.le,ht.2.le⟩))
      rw[hδ1] at hT
      exact hT.mono_left hsub
    obtain ⟨η,hη,hNorm⟩:=actual_rank_bridge_parent_normalized_lift hc W Caps hFirst k j₀ hx
      hζC (hζM.mono_left (fun _ ht=>⟨ht.1.le,ht.2⟩)) hζLim hLow hPhysical hδ0 hδ1 hδL
    have hPref:EqOn (W.Φ∘r) (f^[i.val]∘capChain a g k.val) I₁:=by
      rw[capChain_comp,capChain_comp]
      have hStart:W.Φ 0=f^[i.val] a:=by
        have h:=actual_relative_raw_cap_projected_exact hd (V.full n' i).data.B (V.full n' i).data.D₂
          Caps ⟨0,by omega⟩ zI
        simpa[physicalRankCap,Function.comp_apply,Caps.capStart,hFirst,(hMarks _).1,Census.v0] using! h
      apply actual_cap_chain_eq_on hStart k.val
      intro l hl
      let v:Fin d:=⟨l,hl.trans k.isLt⟩
      intro t ht
      have h:=actual_relative_raw_cap_projected_exact hd (V.full n' i).data.B (V.full n' i).data.D₂ Caps v ht
      rw[actual_physicalRankCap_eq_direct,(hAngles v).1,(hAngles v).2,(hMarks v).1,(hMarks v).2] at h
      have he:=actual_direct_physical_rank_cap_forward (x:=Census.v v) (y:=Census.w v)
        (A:=Census.Uall v) (B:=Census.Vall v) hd hc.1 hs i.val t ht
      have hH:(d:ℝ)^i.val*s=(d:ℝ)^i.val/(d:ℝ)^P:=by dsimp[s];ring
      rw[hH] at he
      simpa[rawCapPath,g,v,hl.trans k.isLt] using! h.trans he.symm
    have hβ:EqOn (W.σ∘η) (f^[i.val]∘β) I₁:=by
      intro t ht
      rw[hNorm ht]
      change join (W.Φ∘r) δ t=f^[i.val] (join (capChain a g k.val) γ t)
      dsimp[ActualB13LandedPathClass.join];split_ifs with e
      · exact hPref ⟨by linarith[ht.1],by linarith⟩
      · rfl
    have hFull:FullPath (positivePostcritical d c)ᶜ (f^[i.val] a) x (f^[i.val]∘β):=by
      have hP:ContinuousOn (W.σ∘η) I₁:=
        (W.A.Qdiff.continuousOn.comp W.D.φd.continuousOn W.D.φb.mapsTo).comp hη.1 hη.2.1
      refine ⟨hP.congr hβ.symm,?_,?_,?_⟩
      · intro t ht he
        by_cases e:t=1
        · rw[e] at he
          have he':f^[i.val] a'∈positivePostcritical d c:=by simpa[β,γ,join_one,directPhysicalRankCap] using he
          exact hSafeEnd _ he'
        · have hP':t∈I₀:=⟨ht.1,lt_of_le_of_ne ht.2 e⟩
          have hNo: f^[i.val] (β t)∉⋃v:Fin P,T.K (n'+1) v:=by
            dsimp[β,ActualB13LandedPathClass.join]
            split_ifs with e'
            · have hT:(2*t)∈I₁:=⟨by linarith[ht.1],by linarith⟩
              have h:=hPref hT
              change W.Φ (r (2*t))=f^[i.val] (capChain a g k.val (2*t)) at h
              rw[←h]
              have hr:FullPath 𝔻 0 (Caps.u k) r:=by
                have h0:rawCapVertex Caps 0=0:=by simp[rawCapVertex,show 0<d by omega,hFirst]
                have hk:rawCapVertex Caps k.val=Caps.u k:=by simp[rawCapVertex,k.isLt]
                simpa[r,h0,hk] using actual_cap_chain_full_path (rawCapVertex Caps) (rawCapPath Caps)
                  (actual_rawCapVertex_mem Caps 0) (fun l hl=>actual_raw_cap_ordered_edge Caps (hl.trans k.isLt))
              exact actual_B8_projection_avoids_all_next_children hc W (hr.2.1 hT)
            · exact hSafePart ⟨by linarith,by linarith[hP'.2]⟩
          exact hNo (actual_positive_postcritical_in_flowers hd (T.p_pos (n'+1))
            (show 0<T.q (n'+1) by have:= (T.qBound (n'+1)).1;omega)
            (T.L (n'+2)) (T.G (n'+2)) he)
      · simp[β,join_zero,actual_cap_chain_start]
      · simp[β,γ,join_one,directPhysicalRankCap,x]
    refine ⟨hFull,?_⟩
    intro M hM
    have hG:=actual_forward_connector_landed_in_single_cell (G n).base.proper i ((G n).base.cells i)
    let i':Fin (T.p (n'+1)):=T.child n' i j₀
    have hi':i'.val=i.val:=by simp[i',j₀,zeroChild,Tower.child,childPhase]
    have hH:=actual_forward_connector_landed_in_single_cell (G (n+1)).base.proper i' ((G (n+1)).base.cells i')
    have hH':LandedPath (phaseHost T (n'+1) (T.child n' i j₀)\{criticalOrbit d c (i.val+1)})
        x (criticalOrbit d c (i.val+1)) (f^[i.val]∘(G (n+1)).base.g):=by
      simpa[hi',x,i',a'] using hH
    have ha:f^[i.val] a∈T.K n' i:=(actual_state_next_flowers hd (T.qBound n').1 hc (T.yPeriod n')
      (show (0:ℝ)<1 by norm_num) (T.L n') (T.L (n'+1)) (T.G n') (T.G (n'+1))
      (T.cell n') (T.cell (n'+1)) (T.nest n') i).2.2.1
    have hη0:η 0=W.D.ψ (W.A.H (f^[i.val] a)):=by
      rw[hη.2.2.1,←hFirst]
      have hp := Caps.uPin ⟨0,by omega⟩
      rw [(hMarks _).1,Census.v0] at hp
      exact hp
    have hη':FullPath 𝔻 (W.D.ψ (W.A.H (f^[i.val] a))) (W.D.ψ (W.A.H x)) η:=
      ⟨hη.1,hη.2.1,hη0,hη.2.2.2⟩
    have hSafe:∀t∈I₁,(f^[i.val]∘β) t≠criticalOrbit d c (i.val+1):=by
      intro t ht e
      apply hFull.2.1 ht
      rw[e]
      exact finitePostcritical_subset_positive d c (i.val+1) (⟨i.val+1,⟨by omega,le_rfl⟩,rfl⟩)
    exact actual_one_step_fixed_terminal_prefix_stabilization V n' i j₀ hM hG hH' ha hx hη' hβ hSafe
  refine ⟨β,?_,?_,hAll⟩
  exact ⟨⟨Census,hCyc,k,R.base.α,hAngle,⟨hLU,hUV⟩,rfl⟩,R.base.phase⟩
  let i₀:Fin (T.p n'):=⟨0,T.p_pos n'⟩
  simpa[i₀,Function.comp_def,iterate_zero,id_eq,a,a'] using (hAll i₀).1

end GeneralMultibrot.ActualNormalizedFilledEnd
