/- SOURCE ONLY. One finite original grid G and one original Q
have already supplied the right physical rank family and the
literal OriginalTerminalAt packet. Use that SAME Q in the
fixed normalized patch. The true forward phase limits are
derived from the fixed pre-Q seed, not assigned anew; the
patch preserves every actual terminal trace by its fixed
Green cap. No claim to compare terminal paths in a larger
punctured complement than the packet's literal horizon. -/
module
public import GeneralMultibrot.ActualB13AllDepthFixedEComparison
public import GeneralMultibrot.ActualB13ForwardETrueOriginalFamily
public import GeneralMultibrot.ActualB13OriginalCompleteGridAndTerminalPaths
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseABoundedMetricTower
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_fixed_E_from_same_original_registry {d N M:ℕ}(hd:2≤d)(hN:0<N)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(D:SharedRelativeCharts S)(P:PhaseFamily D)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j D.x→P.Ha j u=P.Hb j u)
    (Ja Jb Q:ℂ≃ₜℂ)(hJa:∀z,Ja z=D.Ca.J z)(hJb:∀z,Jb z=D.Cb.J z)
    {βa βb βQ:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    (hQQ:NoWanderingDomains.IsQCAnalytic Q βQ)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b D.Ca.a D.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb:ℝ}(Ta:Tower hd D.Ca.a bound Ba)(Tb:Tower hd D.Cb.a bound Bb)
    (l:ℕ)(hp:Ta.p (l+1)=Tb.p (l+1))(hM:Ta.p (l+1)≤M)
    (Ga:FixedModelTerminalAt Ta l)(Gb:FixedModelTerminalAt Tb l)
    {r:ℝ}(Term:OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q l hp r)(hr1:r≤1)
    {ι:Type}(Band:ι→OriginalRawRankBand hd a S.base.left.L)
    (Seed:OriginalForwardRankSeed hd a S.base.left.L){x':ℂ}(hx':x'∈littleFill S.base.right.L)
    (hSeed:Seed.A∈landingAngles d hd b x')
    (hSeedA:Ja Seed.x=(Ta.cell (l+2)).y)(hSeedB:Jb x'=(Tb.cell (l+2)).y)
    {Bseed:ℝ}
    (hBA:Bseed∈landingAngles d hd D.Ca.a (Ja Seed.x))
    (hBB:Bseed∈landingAngles d hd D.Cb.a (Jb x'))
    (hSeedLimA:Tendsto (fun t=>globalPhi d hd D.Ca.a (Ja
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle Seed.A) t))) (𝓝[>]0) (𝓝 (phaseAngle Bseed)))
    (hSeedLimB:Tendsto (fun t=>globalPhi d hd D.Cb.a (Jb
      (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle Seed.A) t))) (𝓝[>]0) (𝓝 (phaseAngle Bseed)))
    [Finite (OriginalGridIndex Band (Ta.p (l+1)))]
    (G:OriginalGridRegistry Band Seed (Ta.p (l+1)))
    (hYFill:∀i,Q (G.x i)∈littleFill S.base.right.L)
    (hYLand:∀i,G.A i∈landingAngles d hd b (Q (G.x i)))
    (hYSafe:∀i,Q (G.x i)∉positivePostcritical d b)
    (hYForward:∀i:Fin (Ta.p (l+1)),Q (G.x (Sum.inr i))=(criticalIter d b)^[N*i.val] x')
    (hMark:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (N*k))=criticalOrbit d b (N*k))
    (hRay:∀i,∀t:ℝ,0<t→Q
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A i)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (G.A i)) t)
    {R:ℝ}(hR:0<R)(hR1:R≤1)
    (hOuter:∀t≥R,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ)):
    ∃F:ℂ≃ₜℂ,∃βF:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F βF∧
      EqOn F (Jb∘Q∘Ja.symm) (Ja '' physicalGreenCap d a Control.W)∧
      (∀j∈Icc (1:ℕ) M,F (criticalOrbit d D.Ca.a j)=criticalOrbit d D.Cb.a j)∧
      (∀t≥Control.δ,∀θ:ℝ,F (directPhysicalStrip hd D.Ca.a (t,θ))=directPhysicalStrip hd D.Cb.a (t,θ))∧
      let Ea:=forwardAccess d D.Ca.a (cat (highPhysicalArm hd D.Ca.a (Ta.cell (l+2)).y Control.δ 0 Bseed) Ga.g)
      let Eb:=forwardAccess d D.Cb.a (cat (highPhysicalArm hd D.Cb.a (Tb.cell (l+2)).y Control.δ 0 Bseed) Gb.g)
      ∀j∈Icc (1:ℕ) (Ta.p (l+1)),Lnd (finitePostcritical d D.Cb.a (Ta.p (l+1)))ᶜ (F∘Ea j) (Eb j):=by
  classical
  let y:=Q∘G.x
  let i₀:OriginalGridIndex Band (Ta.p (l+1)):=Sum.inr ⟨0,Ta.p_pos (l+1)⟩
  obtain ⟨U,V,hUV,hLand,hLa,hLb,F,βF,hF,hFix,hMk,hHi,hArm,hCaps⟩:=
    actual_fixed_calibrated_cmp_from_true_rank_family hd hN ha hb D P hAligned Ja Jb Q hJa hJb
      hQA hQB hQQ hα hβ hInfA hInfB hCcap Control i₀ G.x y G.A G.r G.s
      G.hFill hYFill G.hLand hYLand G.hSafe hYSafe G.hs G.hPre hMark hRay hR hR1 hOuter
  have hConjA:∀z∈D.Ca.V0,Ja ((criticalIter d a)^[N] z)=criticalIter d D.Ca.a (Ja z):=by
    intro z hz
    simpa only[hJa] using D.Ca.Conj z hz
  have hConjB:∀z∈D.Cb.V0,Jb ((criticalIter d b)^[N] z)=criticalIter d D.Cb.a (Jb z):=by
    intro z hz
    simpa only[hJb] using D.Cb.Conj z hz
  have hIa:Ja '' littleFill S.base.left.L=filledJuliaSet d D.Ca.a:=by simpa only[hJa] using D.Ca.Img
  have hIb:Jb '' littleFill S.base.right.L=filledJuliaSet d D.Cb.a:=by simpa only[hJb] using D.Cb.Img
  have hFwd:=actual_forward_E_true_original_family hd hN Seed.hq ha hb D.Ca.ha.1 D.Cb.ha.1
    S.base.left.L S.base.right.L Ja Jb D.Ca.Vo D.Cb.Vo D.Ca.KV D.Cb.KV hConjA hConjB hIa hIb
    Seed.hx hx' Seed.hA hSeed hBA hBB hSeedLimA hSeedLimB Seed.hFix
  have hXa(i:Fin (Ta.p (l+1))):Ja (G.x (Sum.inr i))=(criticalIter d D.Ca.a)^[i.val] (Ta.cell (l+2)).y:=by
    obtain ⟨_,_,_,_,hJ,_,_,_,_,_,_,_,_⟩:=hFwd i.val
    rw[G.forwardVertex,←hSeedA]
    exact hJ
  have hYb(i:Fin (Ta.p (l+1))):Jb (y (Sum.inr i))=(criticalIter d D.Cb.a)^[i.val] (Tb.cell (l+2)).y:=by
    obtain ⟨_,_,_,_,_,hJ,_,_,_,_,_,_,_⟩:=hFwd i.val
    change Jb (Q (G.x (Sum.inr i)))=_
    rw[hYForward i,←hSeedB]
    exact hJ
  have hTrue(i:Fin (Ta.p (l+1))):Tendsto (fun t=>globalPhi d hd D.Ca.a (Ja
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A (Sum.inr i))) t))) (𝓝[>]0)
      (𝓝 (phaseAngle ((d:ℝ)^i.val*Bseed))):=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩:=hFwd i.val
    rw[G.forwardAngle]
    exact hL
  have hUBy(i:OriginalGridIndex Band (Ta.p (l+1))):U i∈landingAngles d hd D.Cb.a (Jb (y i)):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) D.Cb.a (phaseAngle (U i))) _ _
    rw[hUV]
    exact (hLand i).2
  have hFixPath(i:Fin (Ta.p (l+1))):
      EqOn F (Ja.symm.trans (Q.trans Jb)) (((criticalIter d D.Ca.a)^[i.val]∘Term.g) '' I₁):=by
    intro w hw
    obtain ⟨t,ht,rfl⟩:=hw
    obtain ⟨z,hz,he⟩:=Term.lowA i (Term.pathG i ht)
    exact hFix ⟨z,hz.le.trans (hr1.trans Control.hW),he⟩
  have hBA':Bseed∈landingAngles d hd D.Ca.a (Ta.cell (l+2)).y:=hSeedA ▸ hBA
  have hBB':Bseed∈landingAngles d hd D.Cb.a (Tb.cell (l+2)).y:=hSeedB ▸ hBB
  refine ⟨F,βF,hF,hFix,hMk,hHi,?_⟩
  exact actual_fixed_E_cmp_at_one_depth hd D.Ca.ha D.Cb.ha Ta Tb Ja Jb Q F l hp hM Ga Gb Term
    Control.hδ hBA' hBB' hMk hHi (Ja∘G.x) (Jb∘y) U (fun i=>(hLand i).1) hUBy
    hArm Sum.inr hXa hYb Ja (phaseAngle∘G.A) hLa hTrue hFixPath

end GeneralMultibrot.ActualNormalizedFilledEnd
