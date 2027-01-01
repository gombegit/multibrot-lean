/-  One common original Q and the literal finite grids at
all fine stages produce ONE calibrated F. Its actual finite
dictionary contains every canonical rank, all rotated seed
occurrences (next stage's complete raw fiber), the deepest
reserved seed, initial registered root arm, and all true E
classes. No extra model comparison is selected. -/
module
public import GeneralMultibrot.ActualB13AllDepthFixedEOneComparison
public import GeneralMultibrot.ActualB13OneRegistryAllRankOccurrences
public import GeneralMultibrot.ActualB13ArbitraryBaseModelRayAllResidues
public import GeneralMultibrot.ActualB13DeepestExactSeedOccurrences
public import GeneralMultibrot.ActualB13ActualCmpFromCanonicalFiniteDictionary
@[expose] public section
noncomputable section
open Bornology Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 12000000

private def reindexCensusPeriod {d n m : ℕ} {hd : 2 ≤ d} {c x : ℂ} {A B H : ℝ}
    {K W : Set ℂ} (e : n = m) (R : RawRankCensus hd c m x A B H K W) :
    RawRankCensus hd c n x A B H K W where
  Uall := R.Uall
  Vall := R.Vall
  k := R.k
  v := R.v
  w := R.w
  sorted := R.sorted
  left := by rw [e]; exact R.left
  right := by rw [e]; exact R.right
  bounds := R.bounds
  separation := R.separation
  first := R.first
  last := R.last
  v0 := R.v0
  wlast := R.wlast
  vInj := R.vInj
  wInj := R.wInj
  vFiber := by rw [e]; exact R.vFiber
  wFiber := by rw [e]; exact R.wFiber
  vLand := R.vLand
  wLand := R.wLand
  band := by rw [e]; exact R.band

theorem actual_one_calibrated_dictionary_original_stage_packets
    {d N M H:ℕ}(hd:2≤d)(hN:0<N)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb Q:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb βQ:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    (hQQ:NoWanderingDomains.IsQCAnalytic Q βQ)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b C.Ca.a C.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb Hphys m Hg Cg Hlink C' Cx:ℝ}
    {Ta:Tower hd C.Ca.a bound Ba}{Tb:Tower hd C.Cb.a bound Bb}
    {Va:RetainedB8Tower Ta C.Ca.ha Hphys m Hg Cg}{Vb:RetainedB8Tower Tb C.Cb.ha Hphys m Hg Cg}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    (hp:∀n,Ta.p n=Tb.p n)(hM:∀n≤H,Ta.p (n+1)≤M)
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    (hPhA:∀n,phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A)
    (hPhB:∀n,phaseAngle (Ta.cell (n+1)).B=phaseAngle (Tb.cell (n+1)).B)
    {r:ℝ}(Term:∀j:Fin (H+1),OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q j.val (hp (j.val+1)) r)(hr1:r≤1)
    (Band:∀j:Fin (H+1),Fin (Ta.p (j.val+1))→OriginalRawRankBand hd a S.base.left.L)
    (Seed:Fin (H+1)→OriginalForwardRankSeed hd a S.base.left.L)(x':Fin (H+1)→ℂ)
    (hx':∀j,x' j∈littleFill S.base.right.L)
    (hSeed:∀j,(Seed j).A∈landingAngles d hd b (x' j))
    (hSeedA:∀j,Ja (Seed j).x=(Ta.cell (j.val+2)).y)(hSeedB:∀j,Jb (x' j)=(Tb.cell (j.val+2)).y)
    (hSeedLimA:∀j,Tendsto (fun t=>globalPhi d hd C.Ca.a (Ja
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (Seed j).A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))))
    (hSeedLimB:∀j,Tendsto (fun t=>globalPhi d hd C.Cb.a (Jb
      (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Seed j).A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))))
    (hFin:∀j,Finite (OriginalGridIndex (Band j) (Ta.p (j.val+1))))
    (G:∀j,OriginalGridRegistry (Band j) (Seed j) (Ta.p (j.val+1)))
    (hYFill:∀j i,Q ((G j).x i)∈littleFill S.base.right.L)
    (hYLand:∀j i,(G j).A i∈landingAngles d hd b (Q ((G j).x i)))
    (hYSafe:∀j i,Q ((G j).x i)∉positivePostcritical d b)
    (hYForward:∀j (i:Fin (Ta.p (j.val+1))),Q ((G j).x (Sum.inr i))=(criticalIter d b)^[N*i.val] (x' j))
    (hMark:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (N*k))=criticalOrbit d b (N*k))
    (hRay:∀j i,∀t:ℝ,0<t→Q
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle ((G j).A i)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle ((G j).A i)) t)
    {R:ℝ}(hR:0<R)(hR1:R≤1)
    (hOuter:∀t≥R,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (FillA:Fin (H+1)→Set ℂ)
    (hMraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).m=N*Ta.p (j.val+1)-(N*(i.val+1)-1))
    (hYraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).y=(Band j ⟨0,Ta.p_pos _⟩).y)
    (hFraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).F=(criticalIter d a)^[N*(i.val+1)] '' FillA j)
    (Yraw:Fin (H+1)→Set ℂ)(hYrawSub:∀j,Yraw j⊆littleFill S.base.right.L)
    (hRawMatchA:∀j,TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (range (Band j ⟨0,Ta.p_pos _⟩).R.x)
      (C.Ca.J '' range (Band j ⟨0,Ta.p_pos _⟩).R.x))
    (hRawMatchB:∀j,TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J (Yraw j) (C.Cb.J '' Yraw j))
    (hRawImageA:∀j,C.Ca.J '' range (Band j ⟨0,Ta.p_pos _⟩).R.x=range (TA j.val).census.v)
    (hRawImageB:∀j,C.Cb.J '' Yraw j=range (TB j.val).census.v)
    (hRawQ:∀j,Q '' range (Band j ⟨0,Ta.p_pos _⟩).R.x=Yraw j)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd C.Ca.a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd C.Cb.a (Tb.cell 1).y):
    let I:=Σ j:Fin (H+1),OriginalGridIndex (Band j) (Ta.p (j.val+1))
    let X:=fun j:I=>Ja ((G j.1).x j.2)
    let Y:=fun j:I=>Jb (Q ((G j.1).x j.2))
    ∃F:ℂ≃ₜℂ,∃Θ:I→ℝ,
      ActualSideQC F∧
      (∀t≥Control.δ,∀θ:ℝ,F (directPhysicalStrip hd C.Ca.a (t,θ))=directPhysicalStrip hd C.Cb.a (t,θ))∧
      (∀k<M,F (actualSideMark d C.Ca.a k)=actualSideMark d C.Cb.a k)∧
      (∀i<Ta.p 0,Lnd (finitePostcritical d C.Cb.a M)ᶜ
        (F∘highPhysicalArm hd C.Ca.a ((criticalIter d C.Ca.a)^[i] (Ta.cell 1).y) Control.δ 0 ((d:ℝ)^i*ARoot))
        (highPhysicalArm hd C.Cb.a ((criticalIter d C.Cb.a)^[i] (Tb.cell 1).y) Control.δ 0 ((d:ℝ)^i*ARoot)))∧
      (∀u:I,∀θ:ℝ,phaseAngle θ=phaseAngle (Θ u)→
        Lnd (finitePostcritical d C.Cb.a M)ᶜ (F∘highPhysicalArm hd C.Ca.a (X u) Control.δ 0 θ)
          (highPhysicalArm hd C.Cb.a (Y u) Control.δ 0 θ))∧
      (∀n≤H,∀e<Ta.p (n+1),
        ∃z:ℤ,(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z∧
          (Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z∧
          (∀q,(TB n).census.Uall q=(TA n).census.Uall q+z∧
            (TB n).census.Vall q=(TA n).census.Vall q+z)∧
          ∃L R:Fin d→I,
          (∀q,X (L q)=(criticalIter d C.Ca.a)^[e] ((TA n).census.v q)∧
            Y (L q)=(criticalIter d C.Cb.a)^[e] ((TB n).census.v q)∧
            phaseAngle ((d:ℝ)^e*(TA n).census.Uall q)=phaseAngle (Θ (L q)))∧
          (∀q,X (R q)=(criticalIter d C.Ca.a)^[e] ((TA n).census.w q)∧
            Y (R q)=(criticalIter d C.Cb.a)^[e] ((TB n).census.w q)∧
            phaseAngle ((d:ℝ)^e*(TA n).census.Vall q)=phaseAngle (Θ (R q))))∧
      (∀n<H,∀e<Ta.p (n+2),∃u:I,
        X u=(criticalIter d C.Ca.a)^[e] (Ta.cell (n+2)).y∧
        Y u=(criticalIter d C.Cb.a)^[e] (Tb.cell (n+2)).y∧
        phaseAngle ((d:ℝ)^e*Sa.seedAngle n)=phaseAngle (Θ u))∧
      (∀e<Ta.p (H+1),∃u:I,
        X u=(criticalIter d C.Ca.a)^[e] (Ta.cell (H+2)).y∧
        Y u=(criticalIter d C.Cb.a)^[e] (Tb.cell (H+2)).y∧
        phaseAngle ((d:ℝ)^e*Sa.seedAngle H)=phaseAngle (Θ u))∧
      ∀n≤H,∀k<Ta.p (n+1),Lnd (finitePostcritical d C.Cb.a (Ta.p (n+1)))ᶜ
        (F∘actualStableTrueE Sa Control.δ Sa.seedAngle n k) (actualStableTrueE Sb Control.δ Sa.seedAngle n k):=by
  classical
  intro I XX YY
  have hLandB(n:ℕ):Sa.seedAngle n∈landingAngles d hd C.Cb.a (Tb.cell (n+2)).y:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (phaseAngle (Sa.seedAngle n))) _ _
    rw[hPhase]
    exact Sb.seedLand n
  let j₀:Fin (H+1):=⟨0,Nat.succ_pos H⟩
  obtain ⟨F,βF,hF,hFix,hMk,hHi,U,V,hUV,hLand,hLa,hLb,hArm,hCaps,hE⟩:=
    actual_all_selected_depth_fixed_E_one_comparison hd hN ha hb C P hAligned Ja Jb Q hJa hJb
      hQA hQB hQQ hα hβ hInfA hInfB hCcap Control Ta Tb j₀ Fin.val (fun j=>hp (j.val+1))
      (fun j=>hM j.val (Nat.lt_succ_iff.1 j.isLt))
      (fun j=>(Sa.terminal j.val).base) (fun j=>(Sb.terminal j.val).base)
      Term hr1 Band Seed x' hx' hSeed hSeedA hSeedB (fun j=>Sa.seedAngle j.val)
      (fun j=>by rw [hSeedA]; exact Sa.seedLand j.val) (fun j=>by rw [hSeedB]; exact hLandB j.val) hSeedLimA hSeedLimB hFin G hYFill hYLand hYSafe hYForward hMark hRay hR hR1 hOuter
  have hP(n:ℕ):(criticalIter d C.Cb.a)^[Tb.p (n+1)] (Tb.cell (n+1)).y=(Tb.cell (n+1)).y:=by
    obtain ⟨hP,_⟩:=GeneralMultibrot.ActualPhaseAFlowerGrowth.actual_next_state_anchor hd (Tb.qBound n).1
      (Tb.yPeriod n) (Tb.L n) (Tb.L (n+1)) (Tb.cell n) (Tb.cell (n+1))
    change (criticalIter d C.Cb.a)^[Tb.p n*Tb.q n] (Tb.cell (n+1)).y=_
    rw[iterate_mul]
    exact Function.iterate_fixed hP.periodic.2 (Tb.q n)
  have hAll(j:Fin (H+1)):=actual_one_registry_all_rank_occurrences hd hN (Ta.p_pos (j.val+1)) ha hb C P hAligned
    Ja Jb Q hJa hJb hα hβ hInfA hInfB (Band j) (Seed j) (G j) id
    (hMraw j) (hYraw j) (hFraw j) (hYrawSub j)
    (TA j.val).census (reindexCensusPeriod (hp (j.val+1)) (TB j.val).census)
    (Ta.cell (j.val+1)).gap.2.2.1 (Ta.cell (j.val+1)).gapWidth
    (Tb.cell (j.val+1)).gap.2.2.1 (Tb.cell (j.val+1)).gapWidth
    (hPhA j.val) (hPhB j.val) (by rw[hp];exact hP j.val)
    (hRawMatchA j) (hRawMatchB j) (hRawImageA j) (hRawImageB j) (hRawQ j)
    (fun k=>U ⟨j,k⟩) (fun k=>hLa ⟨j,k⟩) (hRay j)
  have hArb(j:Fin (H+1)){x y:ℂ}{A:ℝ}
      (hx:x∈range (TA j.val).census.v)
      (hla:A∈landingAngles d hd C.Ca.a x)(hlb:A∈landingAngles d hd C.Cb.a y):
      ∀i:Fin (Ta.p (j.val+1)),∃e:OriginalGridIndex (Band j) (Ta.p (j.val+1)),
        Ja ((G j).x e)=(criticalIter d C.Ca.a)^[i.val] x∧
        Jb (Q ((G j).x e))=(criticalIter d C.Cb.a)^[i.val] y∧
        phaseAngle ((d:ℝ)^i.val*A)=phaseAngle (U ⟨j,e⟩):=by
    exact actual_arbitrary_base_model_ray_all_residues hd hN (Ta.p_pos (j.val+1)) ha hb C P hAligned
      Ja Jb Q hJa hJb hα hβ hInfA hInfB (Band j) (Seed j) (G j) id
      (hMraw j) (hYraw j) (hFraw j) (hYrawSub j) (hRawMatchA j) (hRawMatchB j) (hRawQ j)
      (fun k=>U ⟨j,k⟩) (fun k=>hLa ⟨j,k⟩) (hRay j) ((hRawImageA j).symm ▸ hx) hla hlb
  have hRootX:(Ta.cell 1).y∈range (TA j₀.val).census.v:=by
    refine ⟨⟨0,by omega⟩,?_⟩
    exact (TA 0).census.v0
  have hRoot:∀i<Ta.p 0,Lnd (finitePostcritical d C.Cb.a M)ᶜ
      (F∘highPhysicalArm hd C.Ca.a ((criticalIter d C.Ca.a)^[i] (Ta.cell 1).y) Control.δ 0 ((d:ℝ)^i*ARoot))
      (highPhysicalArm hd C.Cb.a ((criticalIter d C.Cb.a)^[i] (Tb.cell 1).y) Control.δ 0 ((d:ℝ)^i*ARoot)):=by
    intro i hi
    have hi':i<Ta.p 1:=by
      change i<Ta.p 0*Ta.q 0
      have hq:2≤Ta.q 0:=(Ta.qBound 0).1
      exact hi.trans_le (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨e,heX,heY,heP⟩:=hArb j₀ hRootX hRa hRb ⟨i,hi'⟩
    have h:=hArm ⟨j₀,e⟩ ((d:ℝ)^i*ARoot) heP
    simpa [heX,heY] using h
  refine ⟨F,U,⟨⟨βF,hF⟩,NoWanderingDomains.SensePreserving.of_orientationPreservingHomeo hF.1⟩,
    hHi,fun k hk=>hMk (k+1) ⟨by omega,by omega⟩,hRoot,hArm,?_,?_,?_,?_⟩
  · intro n hn e he
    let j:Fin (H+1):=⟨n,by omega⟩
    obtain ⟨z,hA,hB,hUV,hEntries⟩:=hAll j
    obtain ⟨L,R,hL,hR⟩:=hEntries ⟨e,he⟩
    exact ⟨z,hA,hB,hUV,fun q=>⟨j,L q⟩,fun q=>⟨j,R q⟩,hL,hR⟩
  · intro n hn e he
    let j:Fin (H+1):=⟨n+1,by omega⟩
    have hx:(Ta.cell (n+2)).y∈range (TA j.val).census.v:=by
      refine ⟨⟨0,by omega⟩,?_⟩
      exact (TA (n+1)).census.v0
    obtain ⟨q,hX,hY,hΘ⟩:=hArb j hx (Sa.seedLand n) (hLandB n) ⟨e,by simpa only[j,Nat.add_assoc,Nat.reduceAdd] using he⟩
    exact ⟨⟨j,q⟩,hX,hY,hΘ⟩
  · intro e he
    let j:Fin (H+1):=⟨H,Nat.lt_succ_self H⟩
    have hCa:∀z∈C.Ca.V0,Ja ((criticalIter d a)^[N] z)=criticalIter d C.Ca.a (Ja z):=by
      intro z hz;simpa only[hJa] using C.Ca.Conj z hz
    have hCb:∀z∈C.Cb.V0,Jb ((criticalIter d b)^[N] z)=criticalIter d C.Cb.a (Jb z):=by
      intro z hz;simpa only[hJb] using C.Cb.Conj z hz
    have hIa:Ja '' littleFill S.base.left.L=filledJuliaSet d C.Ca.a:=by simpa only[hJa] using C.Ca.Img
    have hIb:Jb '' littleFill S.base.right.L=filledJuliaSet d C.Cb.a:=by simpa only[hJb] using C.Cb.Img
    have H:=actual_deepest_exact_seed_occurrences hN ha.1 hb.1 C.Ca.ha.1 C.Cb.ha.1 S.base.right.L
      (Band j) (Seed j) (G j) Ja Jb Q C.Ca.Vo C.Cb.Vo C.Ca.KV C.Cb.KV hCa hCb hIa hIb
      (hx' j) (hSeed j) (hSeedA j) (hSeedB j) (Sa.seedLand j.val) (hLandB j.val)
      (hSeedLimA j) (hSeedLimB j) (hYForward j) (fun k=>U ⟨j,k⟩) (fun k=>hLa ⟨j,k⟩) ⟨e,he⟩
    exact ⟨⟨j,Sum.inr ⟨e,he⟩⟩,H⟩
  · intro n hn k hk
    let j:Fin (H+1):=⟨n,by omega⟩
    exact hE j (k+1) ⟨by omega,Nat.succ_le_of_lt hk⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
