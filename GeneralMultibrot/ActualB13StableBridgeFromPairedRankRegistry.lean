/- SOURCE ONLY. The actual fixed bridge family retains its
literal rank census, selected rank, unwrapped target ray
and full ordered formula. Cmp consumes full/partial rank
classes from one finite paired registry; no arbitrary cap
replacement by a single exterior interval. -/
module
public import GeneralMultibrot.ActualB13FixedTerminalViaDeepRankComparison
public import GeneralMultibrot.ActualB13OrderedFullPartialBridgeTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_stable_bridge_from_paired_rank_classes
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}
    {ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (F:ℂ→ℂ)(n i M:ℕ)
    (hK:(Sa.metadata n).k=(Sb.metadata n).k)
    (hStart:F ((criticalIter d a)^[i] (Ta.cell (n+2)).y)=
      (criticalIter d b)^[i] (Tb.cell (n+2)).y)
    (hFull:∀k:Fin d,k.val<(Sa.metadata n).k.val→
      let A:=(Sa.metadata n).Census
      let B:=(Sb.metadata n).Census
      Lnd (finitePostcritical d b M)ᶜ
        (F∘directPhysicalRankCap hd a
          ((criticalIter d a)^[i] (A.v k)) ((criticalIter d a)^[i] (A.w k))
          ((d:ℝ)^i*A.Uall k) ((d:ℝ)^i*A.Vall k)
          ((d:ℝ)^i*(1/(d:ℝ)^(Ta.p (n+2)))))
        (directPhysicalRankCap hd b
          ((criticalIter d b)^[i] (B.v k)) ((criticalIter d b)^[i] (B.w k))
          ((d:ℝ)^i*B.Uall k) ((d:ℝ)^i*B.Vall k)
          ((d:ℝ)^i*(1/(d:ℝ)^(Tb.p (n+2))))))
    (hPartial:
      let A:=Sa.metadata n
      let B:=Sb.metadata n
      Lnd (finitePostcritical d b M)ᶜ
        (F∘directPhysicalRankCap hd a
          ((criticalIter d a)^[i] (A.Census.v A.k)) ((criticalIter d a)^[i] (Ta.cell (n+3)).y)
          ((d:ℝ)^i*A.Census.Uall A.k) ((d:ℝ)^i*A.α)
          ((d:ℝ)^i*(1/(d:ℝ)^(Ta.p (n+2)))))
        (directPhysicalRankCap hd b
          ((criticalIter d b)^[i] (B.Census.v B.k)) ((criticalIter d b)^[i] (Tb.cell (n+3)).y)
          ((d:ℝ)^i*B.Census.Uall B.k) ((d:ℝ)^i*B.α)
          ((d:ℝ)^i*(1/(d:ℝ)^(Tb.p (n+2)))))):
    Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[i]∘Sa.bridge n) ((criticalIter d b)^[i]∘Sb.bridge n):=by
  let A:=Sa.metadata n
  let B:=Sb.metadata n
  obtain ⟨hPa,_⟩:=actual_next_state_anchor hd (Ta.qBound (n+1)).1 (Ta.yPeriod (n+1))
    (Ta.L (n+1)) (Ta.L (n+2)) (Ta.cell (n+1)) (Ta.cell (n+2))
  obtain ⟨hPb,_⟩:=actual_next_state_anchor hd (Tb.qBound (n+1)).1 (Tb.yPeriod (n+1))
    (Tb.L (n+1)) (Tb.L (n+2)) (Tb.cell (n+1)) (Tb.cell (n+2))
  obtain ⟨hPa',_⟩:=actual_next_state_anchor hd (Ta.qBound (n+2)).1 (Ta.yPeriod (n+2))
    (Ta.L (n+2)) (Ta.L (n+3)) (Ta.cell (n+2)) (Ta.cell (n+3))
  obtain ⟨hPb',_⟩:=actual_next_state_anchor hd (Tb.qBound (n+2)).1 (Tb.yPeriod (n+2))
    (Tb.L (n+2)) (Tb.L (n+3)) (Tb.cell (n+2)) (Tb.cell (n+3))
  have hSafeA:∀j:Fin d,(criticalIter d a)^[i] (A.Census.v j)∉positivePostcritical d a:=by
    intro j
    have h:= (show A.Census.v j∈{z|z∈criticalIter d a ''GeneralMultibrot.LittleReturnGeometry.littleFill (Ta.L (n+2))∧
      (criticalIter d a)^[Ta.p (n+2)] z=(Ta.cell (n+2)).y} from A.Census.vFiber ▸ mem_range_self j).2
    exact actual_preperiodic_forward_avoids_postcritical ha (Ta.p_pos (n+1)) (m:=Ta.p (n+2))
      (by rw[h];exact hPa.periodic.2) _
  have hSafeB:∀j:Fin d,(criticalIter d b)^[i] (B.Census.v j)∉positivePostcritical d b:=by
    intro j
    have h:= (show B.Census.v j∈{z|z∈criticalIter d b ''GeneralMultibrot.LittleReturnGeometry.littleFill (Tb.L (n+2))∧
      (criticalIter d b)^[Tb.p (n+2)] z=(Tb.cell (n+2)).y} from B.Census.vFiber ▸ mem_range_self j).2
    exact actual_preperiodic_forward_avoids_postcritical hb (Tb.p_pos (n+1)) (m:=Tb.p (n+2))
      (by rw[h];exact hPb.periodic.2) _
  have hEndA:(criticalIter d a)^[i] (Ta.cell (n+3)).y∉positivePostcritical d a:=
    actual_preperiodic_forward_avoids_postcritical ha (Ta.p_pos (n+2)) (m:=0)
      (by simpa only[iterate_zero,id_eq] using! hPa'.periodic.2) _
  have hEndB:(criticalIter d b)^[i] (Tb.cell (n+3)).y∉positivePostcritical d b:=
    actual_preperiodic_forward_avoids_postcritical hb (Tb.p_pos (n+2)) (m:=0)
      (by simpa only[iterate_zero,id_eq] using! hPb'.periodic.2) _
  rw[A.bridgeEq,B.bridgeEq]
  rw[←hK]
  apply actual_forward_rank_partial_bridge_transport (O:=(positivePostcritical d a)ᶜ) (O':=(finitePostcritical d b M)ᶜ) ha.1 hb.1 A.Census B.Census A.cyclic B.cyclic A.k
    A.alphaLand B.alphaLand (by positivity) (by positivity) i F
  · simpa using actual_positive_postcritical_in_filled hd ha.1
  · intro z hz
    apply actual_positive_postcritical_in_filled hd hb.1
    apply finitePostcritical_subset_positive d b M
    simpa using hz
  · exact hSafeA
  · intro j he
    exact hSafeB j (finitePostcritical_subset_positive d b M he)
  · exact hEndA
  · exact fun he=>hEndB (finitePostcritical_subset_positive d b M he)
  · exact hStart
  · exact hFull
  · simpa only[A,B,hK] using hPartial

end GeneralMultibrot.ActualNormalizedFilledEnd
