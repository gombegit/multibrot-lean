/- SOURCE ONLY. One finite original grid G and one original Q
have already supplied the right physical rank family and the
literal OriginalTerminalAt packet. Use that SAME Q in the
fixed normalized patch. The true forward phase limits are
derived from the fixed pre-Q seed, not assigned anew; the
patch preserves every actual terminal trace by its fixed
Green cap. No claim to compare terminal paths in a larger
punctured complement than the packet's literal horizon. -/
module
public import GeneralMultibrot.ActualB13FixedEFromSameOriginalRegistry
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

/-- All selected depths use one fixed control and one normalized
comparison F. Each occurrence of a raw-grid label is retained in
the dependent sum, including duplicates at different depths. -/
theorem actual_all_selected_depth_fixed_E_one_comparison
    {d N M:ℕ}(hd:2≤d)(hN:0<N)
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
    {ι:Type}[Finite ι](j₀:ι)(l:ι→ℕ)
    (hp:∀j,Ta.p (l j+1)=Tb.p (l j+1))(hM:∀j,Ta.p (l j+1)≤M)
    (Ga:∀j,FixedModelTerminalAt Ta (l j))(Gb:∀j,FixedModelTerminalAt Tb (l j))
    {r:ℝ}(Term:∀j,OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q (l j) (hp j) r)(hr1:r≤1)
    {κ:ι→Type}(Band:∀j,κ j→OriginalRawRankBand hd a S.base.left.L)
    (Seed:ι→OriginalForwardRankSeed hd a S.base.left.L)(x':ι→ℂ)
    (hx':∀j,x' j∈littleFill S.base.right.L)
    (hSeed:∀j,(Seed j).A∈landingAngles d hd b (x' j))
    (hSeedA:∀j,Ja (Seed j).x=(Ta.cell (l j+2)).y)(hSeedB:∀j,Jb (x' j)=(Tb.cell (l j+2)).y)
    (Bseed:ι→ℝ)
    (hBA:∀j,Bseed j∈landingAngles d hd D.Ca.a (Ja (Seed j).x))
    (hBB:∀j,Bseed j∈landingAngles d hd D.Cb.a (Jb (x' j)))
    (hSeedLimA:∀j,Tendsto (fun t=>globalPhi d hd D.Ca.a (Ja
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (Seed j).A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Bseed j))))
    (hSeedLimB:∀j,Tendsto (fun t=>globalPhi d hd D.Cb.a (Jb
      (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Seed j).A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Bseed j))))
    (hFin:∀j,Finite (OriginalGridIndex (Band j) (Ta.p (l j+1))))
    (G:∀j,OriginalGridRegistry (Band j) (Seed j) (Ta.p (l j+1)))
    (hYFill:∀j i,Q ((G j).x i)∈littleFill S.base.right.L)
    (hYLand:∀j i,(G j).A i∈landingAngles d hd b (Q ((G j).x i)))
    (hYSafe:∀j i,Q ((G j).x i)∉positivePostcritical d b)
    (hYForward:∀j (i:Fin (Ta.p (l j+1))),Q ((G j).x (Sum.inr i))=(criticalIter d b)^[N*i.val] (x' j))
    (hMark:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (N*k))=criticalOrbit d b (N*k))
    (hRay:∀j i,∀t:ℝ,0<t→Q
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle ((G j).A i)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle ((G j).A i)) t)
    {R:ℝ}(hR:0<R)(hR1:R≤1)
    (hOuter:∀t≥R,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ)):
    ∃F:ℂ≃ₜℂ,∃βF:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F βF∧
      EqOn F (Jb∘Q∘Ja.symm) (Ja '' physicalGreenCap d a Control.W)∧
      (∀k∈Icc (1:ℕ) M,F (criticalOrbit d D.Ca.a k)=criticalOrbit d D.Cb.a k)∧
      (∀t≥Control.δ,∀θ:ℝ,F (directPhysicalStrip hd D.Ca.a (t,θ))=directPhysicalStrip hd D.Cb.a (t,θ))∧
      ∃U V:(Σ j:ι,OriginalGridIndex (Band j) (Ta.p (l j+1)))→ℝ,
      (∀p,phaseAngle (U p)=phaseAngle (V p))∧
      (∀p,U p∈landingAngles d hd D.Ca.a (Ja ((G p.1).x p.2))∧
        V p∈landingAngles d hd D.Cb.a (Jb (Q ((G p.1).x p.2))))∧
      (∀p,Tendsto (fun t=>globalPhi d hd D.Ca.a (Ja
        (rayPt (fun z=>globalChi d hd z.1 z.2) a (phaseAngle ((G p.1).A p.2)) t))) (𝓝[>]0) (𝓝 (phaseAngle (U p))))∧
      (∀p,Tendsto (fun t=>globalPhi d hd D.Cb.a (Jb
        (rayPt (fun z=>globalChi d hd z.1 z.2) b (phaseAngle ((G p.1).A p.2)) t))) (𝓝[>]0) (𝓝 (phaseAngle (V p))))∧
      (∀p,∀A':ℝ,phaseAngle A'=phaseAngle (U p)→Lnd (finitePostcritical d D.Cb.a M)ᶜ
        (F∘highPhysicalArm hd D.Ca.a (Ja ((G p.1).x p.2)) Control.δ 0 A')
        (highPhysicalArm hd D.Cb.a (Jb (Q ((G p.1).x p.2))) Control.δ 0 A'))∧
      (∀p p',∀A' B' s s':ℝ,phaseAngle A'=phaseAngle (U p)→phaseAngle B'=phaseAngle (U p')→
        0<s→0<s'→Lnd (finitePostcritical d D.Cb.a M)ᶜ
          (F∘directPhysicalRankCap hd D.Ca.a (Ja ((G p.1).x p.2)) (Ja ((G p'.1).x p'.2)) A' B' s)
          (directPhysicalRankCap hd D.Cb.a (Jb (Q ((G p.1).x p.2))) (Jb (Q ((G p'.1).x p'.2))) A' B' s'))∧
      ∀j:ι,
      let Ea:=forwardAccess d D.Ca.a (cat (highPhysicalArm hd D.Ca.a (Ta.cell (l j+2)).y Control.δ 0 (Bseed j)) (Ga j).g)
      let Eb:=forwardAccess d D.Cb.a (cat (highPhysicalArm hd D.Cb.a (Tb.cell (l j+2)).y Control.δ 0 (Bseed j)) (Gb j).g)
      ∀k∈Icc (1:ℕ) (Ta.p (l j+1)),Lnd (finitePostcritical d D.Cb.a (Ta.p (l j+1)))ᶜ (F∘Ea k) (Eb k):=by
  classical
  letI (j:ι):Finite (OriginalGridIndex (Band j) (Ta.p (l j+1))):=hFin j
  let Index:=Σ j:ι,OriginalGridIndex (Band j) (Ta.p (l j+1))
  letI:Finite Index:=by dsimp[Index];infer_instance
  let x:Index→ℂ:=fun p=>(G p.1).x p.2
  let y:Index→ℂ:=Q∘x
  let A:Index→ℝ:=fun p=>(G p.1).A p.2
  let m:Index→ℕ:=fun p=>(G p.1).r p.2
  let q:Index→ℕ:=fun p=>(G p.1).s p.2
  let i₀:Index:=⟨j₀,Sum.inr ⟨0,Ta.p_pos (l j₀+1)⟩⟩
  obtain ⟨U,V,hUV,hLand,hLa,hLb,F,βF,hF,hFix,hMk,hHi,hArm,hCaps⟩:=
    actual_fixed_calibrated_cmp_from_true_rank_family hd hN ha hb D P hAligned Ja Jb Q hJa hJb
      hQA hQB hQQ hα hβ hInfA hInfB hCcap Control i₀ x y A m q
      (fun p=>(G p.1).hFill p.2) (fun p=>hYFill p.1 p.2)
      (fun p=>(G p.1).hLand p.2) (fun p=>hYLand p.1 p.2)
      (fun p=>(G p.1).hSafe p.2) (fun p=>hYSafe p.1 p.2)
      (fun p=>(G p.1).hs p.2) (fun p=>(G p.1).hPre p.2) hMark
      (fun p=>hRay p.1 p.2) hR hR1 hOuter
  have hConjA:∀z∈D.Ca.V0,Ja ((criticalIter d a)^[N] z)=criticalIter d D.Ca.a (Ja z):=by
    intro z hz
    simpa only[hJa] using D.Ca.Conj z hz
  have hConjB:∀z∈D.Cb.V0,Jb ((criticalIter d b)^[N] z)=criticalIter d D.Cb.a (Jb z):=by
    intro z hz
    simpa only[hJb] using D.Cb.Conj z hz
  have hIa:Ja '' littleFill S.base.left.L=filledJuliaSet d D.Ca.a:=by simpa only[hJa] using D.Ca.Img
  have hIb:Jb '' littleFill S.base.right.L=filledJuliaSet d D.Cb.a:=by simpa only[hJb] using D.Cb.Img
  have hUBy(p:Index):U p∈landingAngles d hd D.Cb.a (Jb (y p)):=by
    change Tendsto (rayPt (fun v=>globalChi d hd v.1 v.2) D.Cb.a (phaseAngle (U p))) _ _
    rw[hUV]
    exact (hLand p).2
  refine ⟨F,βF,hF,hFix,hMk,hHi,U,V,hUV,hLand,hLa,hLb,hArm,hCaps,?_⟩
  intro j
  let e:Fin (Ta.p (l j+1))→Index:=fun i=>⟨j,Sum.inr i⟩
  have hFwd:=actual_forward_E_true_original_family hd hN (Seed j).hq ha hb D.Ca.ha.1 D.Cb.ha.1
    S.base.left.L S.base.right.L Ja Jb D.Ca.Vo D.Cb.Vo D.Ca.KV D.Cb.KV hConjA hConjB hIa hIb
    (Seed j).hx (hx' j) (Seed j).hA (hSeed j) (hBA j) (hBB j) (hSeedLimA j) (hSeedLimB j) (Seed j).hFix
  have hXa(i:Fin (Ta.p (l j+1))):Ja (x (e i))=(criticalIter d D.Ca.a)^[i.val] (Ta.cell (l j+2)).y:=by
    obtain ⟨_,_,_,_,hJ,_,_,_,_,_,_,_,_⟩:=hFwd i.val
    change Ja ((G j).x (Sum.inr i))=_
    rw[(G j).forwardVertex,←hSeedA j]
    exact hJ
  have hYb(i:Fin (Ta.p (l j+1))):Jb (y (e i))=(criticalIter d D.Cb.a)^[i.val] (Tb.cell (l j+2)).y:=by
    obtain ⟨_,_,_,_,_,hJ,_,_,_,_,_,_,_⟩:=hFwd i.val
    change Jb (Q ((G j).x (Sum.inr i)))=_
    rw[hYForward j i,←hSeedB j]
    exact hJ
  have hTrue(i:Fin (Ta.p (l j+1))):Tendsto (fun t=>globalPhi d hd D.Ca.a (Ja
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (A (e i))) t))) (𝓝[>]0)
      (𝓝 (phaseAngle ((d:ℝ)^i.val*Bseed j))):=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩:=hFwd i.val
    change Tendsto (fun t=>globalPhi d hd D.Ca.a (Ja
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle ((G j).A (Sum.inr i))) t))) _ _
    rw[(G j).forwardAngle]
    exact hL
  have hFixPath(i:Fin (Ta.p (l j+1))):
      EqOn F (Ja.symm.trans (Q.trans Jb)) (((criticalIter d D.Ca.a)^[i.val]∘(Term j).g) '' I₁):=by
    intro w hw
    obtain ⟨t,ht,rfl⟩:=hw
    obtain ⟨z,hz,he⟩:=(Term j).lowA i ((Term j).pathG i ht)
    exact hFix ⟨z,(show greenPotential d a z<r from hz).le.trans (hr1.trans Control.hW),he⟩
  have hBA':Bseed j∈landingAngles d hd D.Ca.a (Ta.cell (l j+2)).y:=hSeedA j ▸ hBA j
  have hBB':Bseed j∈landingAngles d hd D.Cb.a (Tb.cell (l j+2)).y:=hSeedB j ▸ hBB j
  exact actual_fixed_E_cmp_at_one_depth hd D.Ca.ha D.Cb.ha Ta Tb Ja Jb Q F (l j) (hp j) (hM j) (Ga j) (Gb j) (Term j)
    Control.hδ hBA' hBB' hMk hHi (Ja∘x) (Jb∘y) U (fun p=>(hLand p).1) hUBy
    hArm e hXa hYb Ja (phaseAngle∘A) hLa hTrue hFixPath

end GeneralMultibrot.ActualNormalizedFilledEnd
