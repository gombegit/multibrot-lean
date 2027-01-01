/- Exact three-consecutive-stage all-record reduction for narrow copies of an
arbitrary fixed-base tail. The ordinary input is a COPY estimate only.
The hard whole-limb bound transfers by exact physical root and cut
uniqueness and the actual Stage center chooses the correct side. -/
module
public import GeneralMultibrot.ActualTailRecordAllCopyReduction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualDelayChain UnboundedActualTailDelay ActualSatelliteCopyStage
open ActualSatelliteClosedLimb ActualDynamicalRayOrder ActualDynamicalBoettcher
open ParameterRaysCore UnramifiedRaySwitch ActualParameterShiftedModel ActualParamRayExterior
variable [Deg:CuspDegree]
set_option maxHeartbeats 2800000

/-- Remaining ordinary estimate on the actual narrow survivor copy for
three genuine consecutive stages, all on actual named links and the
same physical source parameter. The older stage is necessary in the mixed regime.
No estimate on the entire ordinary wake is asserted. -/
def OrdinaryTailRecordTripleCopyEstimate (E:ExteriorData Deg.d)(pBase:ℕ)(cBase:ℂ)(b θ β C:ℝ)(Qmin:ℕ):Prop:=
  ∀ Q p k:ℕ,Qmin≤Q→2≤Q→k≤Q→
    ∀ a c c' x:ℂ,Tail Deg.d Q pBase cBase p a→Link Deg.d p k a c→Link Deg.d (p*k) Q c c'→
    ∀ pOld kOld:ℕ,∀ aOld:ℂ,p=pOld*kOld→kOld≤Q→
    Tail Deg.d Q pBase cBase pOld aOld→Link Deg.d pOld kOld aOld a→
    ∀ P₀:Stage Deg.hd E x pOld kOld,∀ P:Stage Deg.hd E x p k,∀ S:Stage Deg.hd E x (p*k) Q,
    P₀.center=a→P.center=c→S.center=c'→IsConnected S.copy→
    ∀ (A:HyperbolicMultiplierChart Deg.d (p*k) c) (F:ℂ→ℂ) (ζ r z:ℂ),
    A.ψ 0=c→ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F A.ψ (ball 0 1)→
    InjOn F (closedBall (0:ℂ) 1)→F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→
    F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a)→
    (∃ z₀:ℂ,ExactPeriodicPoint Deg.d (F 1) z₀ p∧IsPrimitiveRoot (cycleMultiplier Deg.d (F 1) z₀ p) k)→
    ‖ζ‖=1→F ζ=r→ExactPeriodicPoint Deg.d r z (p*k)→
    ζ^(Deg.d-1)=cycleMultiplier Deg.d r z (p*k)→
    IsPrimitiveRoot (cycleMultiplier Deg.d r z (p*k)) Q → (r ∈ closure (connectedComponentIn (hyperbolicLocus Deg.d) c')) →
    P.r=F 1→S.r=r→
    ((Q:ℝ)^(-b)≤‖ζ-1‖ ∨ (k:ℝ)≤(Q:ℝ)^θ)→
    ∀ u∈S.copy,∀v∈S.copy,‖u-v‖≤C*‖deriv A.ψ 0‖/(Q:ℝ)^β

/-- Once the actual ordinary survivor-copy estimate is supplied, every
large record along a genuine fixed-base Tail contracts its entire
actual narrow Stage copy, including the physical root. -/
theorem actual_all_tail_record_triple_copies_of_ordinary {pBase:ℕ}{cBase:ℂ}(hcBase:IsCenter Deg.d cBase pBase)
    (E:ExteriorData Deg.d)(hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)
    {b θ β C₀:ℝ}(hθ:0<θ)(hθ1:θ<1)(hb:θ<b)(hβ:0<β)(hC₀:0<C₀)
    {Qord:ℕ}(hOrd:OrdinaryTailRecordTripleCopyEstimate E pBase cBase b θ β C₀ Qord):
    ∃ C:ℝ,0<C∧∃ Qmin:ℕ,∃ growth:ℕ→ℝ,Tendsto growth atTop atTop∧
      ∀ Q p k:ℕ,Qmin≤Q→k≤Q→
      ∀ a c c' x:ℂ,Tail Deg.d Q pBase cBase p a→Link Deg.d p k a c→Link Deg.d (p*k) Q c c'→
      ∀ pOld kOld:ℕ,∀ aOld:ℂ,p=pOld*kOld→kOld≤Q→
      Tail Deg.d Q pBase cBase pOld aOld→Link Deg.d pOld kOld aOld a→
      ∀ P₀:Stage Deg.hd E x pOld kOld,∀ P:Stage Deg.hd E x p k,∀ S:Stage Deg.hd E x (p*k) Q,
      P₀.center=a→P.center=c→S.center=c'→
      ∃ A:HyperbolicMultiplierChart Deg.d (p*k) c,
        ∀ u∈S.copy,∀ v∈S.copy,‖u-v‖≤C*‖deriv A.ψ 0‖/growth Q:=by
  obtain ⟨CH,hCH,QH,hClass⟩:=actual_tail_record_hard_or_ordinary hcBase E hE hΦ hθ hθ1 hb
  let C:=max CH C₀
  let growth (Q:ℕ):ℝ:=min ((Q:ℝ)^β) (⌊(Q:ℝ)^(θ/2)⌋₊:ℝ)
  have hFirst:Tendsto (fun Q:ℕ=>(Q:ℝ)^β) atTop atTop:=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  have hSecond:Tendsto (fun Q:ℕ=>(⌊(Q:ℝ)^(θ/2)⌋₊:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (half_pos hθ)).comp tendsto_natCast_atTop_atTop))
  have hG:Tendsto growth atTop atTop:=by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hFirst.eventually_ge_atTop b,hSecond.eventually_ge_atTop b] with Q h1 h2
    exact le_min h1 h2
  obtain ⟨QG,hQG⟩:=eventually_atTop.1 (hG.eventually_gt_atTop (0:ℝ))
  let Qmin:=max 2 (max QH (max Qord QG))
  refine ⟨C,hCH.trans_le (le_max_left _ _),Qmin,growth,hG,?_⟩
  intro Q p k hQ hk a c c' x hCh hLink hNext pOld kOld aOld hOldPer hOldQ hOldTail hOldLink P₀ P S hOldCenter hPcenter hScenter
  have hQ2:2≤Q:=(le_max_left _ _).trans hQ
  have hHQ:QH≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hOQ:Qord≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hGQ:QG≤Q:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hPos:0<growth Q:=hQG Q hGQ
  obtain ⟨A,F,ζ,r,z,hA0,hF,hFE,hFI,hImg,hAnc,hFM,hζ,hFζ,hz,hPow,hPrim,hrC,hCase⟩:=
    hClass Q p k hHQ hk a c c' hCh hLink hNext
  have hPC:F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) P.center):=by
    rw [hPcenter,←hImg]
    exact ⟨1,mem_closedBall_zero_iff.2 (by simp),rfl⟩
  obtain ⟨z₀,hz₀,hμ₀⟩:=hFM
  have hPR:P.r=F 1:=P.root_eq_of_named_satellite hE hz₀ hμ₀ hPC
  have hSC:r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) S.center):=by rwa [hScenter]
  have hSR:S.r=r:=S.root_eq_of_named_satellite hE hz hPrim hSC
  have hConn:=S.connected hE
  have hCompare (V D:ℝ)(hV:0≤V)(hVC:V≤C)(hGD:growth Q≤D):
      V*‖deriv A.ψ 0‖/D≤C*‖deriv A.ψ 0‖/growth Q:=by
    have hD:0<D:=hPos.trans_le hGD
    calc
      _≤C*‖deriv A.ψ 0‖/D:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hVC (norm_nonneg _)) hD.le
      _≤_:=div_le_div_of_nonneg_left (by positivity) hPos hGD
  have hOrd' (hCond:(Q:ℝ)^(-b)≤‖ζ-1‖ ∨ (k:ℝ)≤(Q:ℝ)^θ):
      ∀u∈S.copy,∀v∈S.copy,‖u-v‖≤C*‖deriv A.ψ 0‖/growth Q:=by
    have h:=hOrd Q p k hOQ hQ2 hk a c c' x hCh hLink hNext pOld kOld aOld hOldPer hOldQ hOldTail hOldLink P₀ P S hOldCenter hPcenter hScenter hConn
      A F ζ r z hA0 hF hFE hFI hImg hAnc ⟨z₀,hz₀,hμ₀⟩ hζ hFζ hz hPow hPrim hrC hPR hSR hCond
    intro u hu v hv
    exact (h u hu v hv).trans (hCompare C₀ _ hC₀.le (le_max_right _ _) (min_le_left _ _))
  refine ⟨A,?_⟩
  rcases hCase with hFar|hSmall|hHard
  · exact hOrd' (Or.inl hFar)
  · exact hOrd' (Or.inr hSmall)
  · obtain ⟨α,γ,hAB,hB1,hAL,hBL,hInside,hDiam⟩:=hHard
    have hi:S.center∈Wake E α γ r (parameterStrip E (1,(α+γ)/2)):=by rwa [hScenter]
    have hSub:=S.copy_subset_named_limb hE hz hPrim hSC hAB hB1 hAL hBL hi
    intro u hu v hv
    exact (hDiam u (hSub hu) v (hSub hv)).trans (hCompare CH _ hCH.le (le_max_left _ _) (min_le_right _ _))
end GeneralMultibrot.ActualSibling21
