/- In the genuine normalized satellite beta-side backward chain,
the zero-bin marker is a noncut point of the entire actual
selected inverse bush at every relative depth. All prerequisites
of the generic noncut-bush theorem follow from actual complete
fat-chain components, one true closed beta-window branch and
the other phase exclusion from the original critical sector. -/
module
public import GeneralMultibrot.ActualDLInverseBushTipNoncut
public import GeneralMultibrot.ActualDLBetaWindowHost
public import GeneralMultibrot.ActualDLModelPhaseCriticalGap
public import GeneralMultibrot.ActualDLPhysicalFatComponents
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLInverseBushTipNoncut GeneralMultibrot.ActualDLBetaWindowHost
open GeneralMultibrot.ActualDLModelPhaseCriticalGap GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualDLThinInversePetalFamily
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualDLNormalizedZeroBushNoncut
set_option maxHeartbeats 2300000

/-- Actual backward-chain zero-tip noncut in the entire normalized
selected inverse bush. All the hypotheses are actual geometry
produced by the normalized fat-chain/closed-window construction.
No further local injectivity, target unique incidence or inverse
petal noncut condition appears. -/
theorem actual_normalized_zero_chain_bush_noncut {d q:ℕ}{hd:2≤d}{c a β:ℂ}
    (hc:c∈RepellingInfinite d)(hq:2≤q)(ha:ExactPeriodicPoint d c a 1)(hRep:1<‖cycleMultiplier d c a 1‖)
    (hβ:criticalIter d c β=β)(hβ0:(0:ℝ)∈landingAngles d hd c β)
    (P:MarkedReturnData d q c)(haK:a∈littleFill P.L)
    {A:ℝ}(hA:A∈landingAngles d hd c a)(hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (V:ℕ→RaySector hd c)(hV0:(V 0).x=a)
    (hCrit:NextGap (landingAngles d hd c a) (V 0).A (V 0).B)(hZero:(0:ℂ)∈(V 0).reg)
    (hAL:∀t,(V t).A<0)(hBL:∀t,0<(V t).B)
    (hScaleA:∀t,(V (t+1)).A=(V t).A/(d:ℝ))(hScaleB:∀t,(V (t+1)).B=(V t).B/(d:ℝ))
    (hβV:∀t,β∈(V t).reg)(hNo:∀t,(V t).x≠c)(hCf:∀t,c∉(V t).reg)
    (hStep:∀t,criticalIter d c (V (t+1)).x=(V t).x)(hNe:(V 1).x≠a)
    (R:ℕ→Set ℂ)(hR0:R 0=littleFill P.L)
    (hR:∀t,IsCompact (R t)∧IsConnected (R t)∧IsPreconnected (R t)ᶜ∧(R t).Nontrivial)
    (hTouch:∀t,R t∩R (t+1)={(V (t+1)).x})
    (hWin:∀t,R t⊆closure (V t).reg∩filledJuliaSet d c)
    (hComp:∀t s,t≤s→∀z∈R t,R t=connectedComponentIn (((criticalIter d c)^[s])⁻¹'((criticalIter d c)^[s-t] ''littleFill P.L)) z)
    (s:ℕ):
    let B:=⋃i:Fin q,(criticalIter d c)^[i.val] ''littleFill P.L
    let W:=connectedComponentIn (((criticalIter d c)^[s])⁻¹'B) a
    let w:=(V (s+1)).x
    w∈W∧IsPreconnected (W\{w}):=by
  let g:=criticalIter d c
  let K:=littleFill P.L
  let B:Fin q→Set ℂ:=fun i=>g^[i.val] ''K
  let Bush:=⋃i,B i
  let W:=connectedComponentIn ((g^[s])⁻¹'Bush) a
  let w:=(V (s+1)).x
  let x:=(V 1).x
  let i₀:Fin q:=⟨0,by omega⟩
  have hB0:B i₀=K:=by simp[B,i₀]
  have haFix:g a=a:=by simpa only[orbitPoint,iterate_one] using ha.periodic.2
  have haB(i:Fin q):a∈B i:= (Function.iterate_fixed haFix i.val) ▸ mem_image_of_mem _ haK
  have hxK:x∈K:=by change x∈littleFill P.L;rw[←hR0];exact ((hTouch 0).symm ▸ mem_singleton x : x∈R 0∩R 1).1
  have hFx:g x=a:=by change criticalIter d c (V (0+1)).x=a;rw[hStep 0,hV0]
  have hwR:w∈R s:=((hTouch s).symm ▸ mem_singleton w : w∈R s∩R (s+1)).1
  have hRet:=actual_return_image_little_fill hd P.L P.component P.connected P.bounded P.zero
  obtain ⟨hKc,hKp,hKf,hKn⟩:=actual_little_fill_geometry hd (by omega:0<q) P.L P.component P.bounded P.full P.skip P.zero
  have hBG(i:Fin q):IsCompact (B i)∧IsConnected (B i)∧IsPreconnected (B i)ᶜ∧(B i).Nontrivial:=by
    obtain ⟨hC,hP,hF⟩:=actual_arbitrary_phase_compact_full hd (by omega:0<q) P.L hKc hKp hKf P.zero hRet i.val
    have he:g^[q-i.val] ''B i=K:=by
      change g^[q-i.val] '' (g^[i.val] '' K)=K
      rw[←image_comp,←iterate_add,show q-i.val+i.val=q from Nat.sub_add_cancel i.isLt.le];exact hRet
    have hN:(B i).Nontrivial:=by
      have hh:(g^[q-i.val] ''B i).Nontrivial:=he.symm ▸ hKn
      obtain ⟨u,⟨v,hv,rfl⟩,z,⟨w,hw,rfl⟩,hne⟩:=hh
      exact ⟨v,hv,w,hw,fun h=>hne (congrArg _ h)⟩
    exact ⟨hC,hP,hF,hN⟩
  have hPhase(j:ℕ):g^[j] ''K⊆Bush:=by
    have he:g^[j] ''K=g^[j%q] ''K:=by
      calc
        g^[j] ''K=g^[j%q+q*(j/q)] ''K:=by rw[Nat.mod_add_div]
        _=g^[j%q] ''K:=by rw[iterate_add,image_comp,actual_return_cycle_image P.L hRet]
    rw[he]
    exact subset_iUnion B ⟨j%q,Nat.mod_lt _ (by omega)⟩
  have hRW(t:ℕ)(ht:t≤s):R t⊆W:=by
    have hRPre:∀t,t≤s→R t⊆(g^[s])⁻¹'Bush:=by
      intro t ht z hz
      have hh:(g^[s]) z∈g^[s-t] ''K:=connectedComponentIn_subset ((g^[s])⁻¹'(g^[s-t] ''K)) z (hComp t s ht z hz ▸ hz)
      exact hPhase _ hh
    induction t with
    | zero=>
      apply (hR 0).2.1.isPreconnected.subset_connectedComponentIn (hR0.symm ▸ haK) (hRPre 0 ht)
    | succ t ih=>
      have htw:(V (t+1)).x∈R t∩R (t+1):=(hTouch t).symm ▸ mem_singleton _
      have hOld:(V (t+1)).x∈W:=ih (by omega) htw.1
      rw[show W=connectedComponentIn ((g^[s])⁻¹'Bush) (V (t+1)).x from connectedComponentIn_eq hOld]
      exact (hR (t+1)).2.1.isPreconnected.subset_connectedComponentIn htw.2 (hRPre _ ht)
  have hwW:w∈W:=hRW s le_rfl hwR
  have hFwxAll:∀s:ℕ,(g^[s]) (V (s+1)).x=(V 1).x:=by
    intro n;induction n with
    | zero=>rfl
    | succ n ih=>
      rw[iterate_succ_apply]
      change (g^[n]) (criticalIter d c (V (n+1+1)).x)=(V 1).x
      rw[hStep (n+1),ih]
  have hFwx:(g^[s]) w=x:=hFwxAll s
  have hOther:=actual_model_other_phase_avoids_critical_gap (B:=(V 0).B) hc.1 hq ha hRep hA hAP hAM hCrit (V 0).B1
    (by simpa only[RaySector.reg,hV0] using hZero) P.L P.component P.connected P.bounded P.full P.skip P.zero haK
  have hxWin:x∈closure (V 0).reg:=by
    dsimp[x]
    have hh:(V 1).x∈R 0∩R 1:=(hTouch 0).symm ▸ mem_singleton _
    exact (hWin 0 hh.1).1
  have hUnique(i:Fin q)(hi:x∈B i):B i=B i₀:=by
    by_cases he:i.val=0
    · exact congrArg B (Fin.ext he)
    · have hD:=hOther i.val (Nat.pos_of_ne_zero he) i.isLt
      exact False.elim (disjoint_left.1 hD ⟨hi,hNe⟩ (by simpa only[RaySector.reg,hV0] using hxWin))
  have hBijWindow:=actual_closed_beta_windows_bijective hc.1 hβ0 hβ V hAL hBL hScaleA hScaleB hβV hNo hCf s 0
  have hBijWindow' : InjOn (g^[s]) (closure (V s).reg∩filledJuliaSet d c):=by simpa only[zero_add] using hBijWindow.injOn
  have hBijR:BijOn (g^[s]) (R s) K:=by
    have hEq:R s=connectedComponentIn ((g^[s])⁻¹'K) w:=by
      simpa only[Nat.sub_self,iterate_zero,image_id] using hComp s s le_rfl w hwR
    have hOnto:g^[s] ''R s=K:=by rw[hEq];exact actual_iterate_full_component_surj hd c hKc ⟨hKn.nonempty,hKp⟩ hKf hKn s w (hFwx.symm ▸ hxK)
    exact ⟨fun z hz=>hOnto ▸ mem_image_of_mem _ hz,hBijWindow'.mono (hWin s),by rw[←hOnto];exact surjOn_image _ _⟩
  have hBij:BijOn (g^[s]) (connectedComponentIn ((g^[s])⁻¹'B i₀) w) (B i₀):=by
    rw[hB0,←show R s=connectedComponentIn ((g^[s])⁻¹'K) w from by simpa only[Nat.sub_self,iterate_zero,image_id] using hComp s s le_rfl w hwR]
    exact hBijR
  have haW:a∈W:=hRW 0 (Nat.zero_le _) (hR0.symm ▸ haK)
  exact ⟨hwW,actual_zero_model_bush_tip_noncut hd (by omega:0<q) hc P haK hFx haFix hxK hA hAP
    B (fun _=>a) haB hBG hB0 hUnique isPreconnected_connectedComponentIn haW rfl hwW hFwx hBij⟩

end GeneralMultibrot.ActualDLNormalizedZeroBushNoncut
