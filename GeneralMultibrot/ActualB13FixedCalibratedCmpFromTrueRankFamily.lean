/- Complete source-level physical comparison on the SAME
aligned shared prefix charts and the ONE true original finite
QC ray motion. All real hybrid log marks and conical approaches
are chosen by the actual local transfer theorem. Their common
model circular phases follow from actual shared-chart angular
rigidity at EVERY marked ray (including preperiodic ranks).
Only then perform the actual exterior QC patch and one common
deck calibration. No normalized parameter-fiber, arbitrary
cap class, or cone hypothesis is inserted. -/
module
public import GeneralMultibrot.ActualB13FixedNormalizedCalibratedRankPatch
public import GeneralMultibrot.ActualB13AlignedRankLogPhases
public import GeneralMultibrot.ActualB13PairedOriginalRankFamily
public import GeneralMultibrot.ActualB13ChosenRealCone
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_fixed_calibrated_cmp_from_true_rank_family {d n M:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(D:SharedRelativeCharts S)(P:PhaseFamily D)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j D.x→P.Ha j u=P.Hb j u)
    (Ja Jb Q:ℂ≃ₜℂ)(hJa:∀z,Ja z=D.Ca.J z)(hJb:∀z,Jb z=D.Cb.J z)
    {βa βb βQ:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    (hQQ:NoWanderingDomains.IsQCAnalytic Q βQ)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b D.Ca.a D.Cb.a Ja Jb Ccap)
    {ι:Type*}[Finite ι](i₀:ι)(x y:ι→ℂ)(A:ι→ℝ)(m q:ι→ℕ)
    (hx:∀i,x i∈littleFill S.base.left.L)(hy:∀i,y i∈littleFill S.base.right.L)
    (hA:∀i,A i∈landingAngles d hd a (x i))(hB:∀i,A i∈landingAngles d hd b (y i))
    (hSafeA:∀i,x i∉positivePostcritical d a)(hSafeB:∀i,y i∉positivePostcritical d b)
    (hq:∀i,0<q i)
    (hPre:∀i,(phaseAngle (A i))^(d^(n*(m i+q i)))=(phaseAngle (A i))^(d^(n*m i)))
    (hQ:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (n*k))=criticalOrbit d b (n*k))
    (hRay:∀i,∀t:ℝ,0<t→Q
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (A i)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (A i)) t)
    {R:ℝ}(hR:0<R)(hR1:R≤1)(hOuter:∀t≥R,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ)):
    ∃Ba Bb:ι→ℝ,
      (∀i,phaseAngle (Ba i)=phaseAngle (Bb i))∧
      (∀i,Ba i∈landingAngles d hd D.Ca.a (Ja (x i))∧Bb i∈landingAngles d hd D.Cb.a (Jb (y i)))∧
      (∀i,Tendsto (fun t=>globalPhi d hd D.Ca.a (Ja
        (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (A i)) t))) (𝓝[>]0) (𝓝 (phaseAngle (Ba i))))∧
      (∀i,Tendsto (fun t=>globalPhi d hd D.Cb.a (Jb
        (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (A i)) t))) (𝓝[>]0) (𝓝 (phaseAngle (Bb i))))∧
      ∃F:ℂ≃ₜℂ,∃βF:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F βF ∧ EqOn F (Jb∘Q∘Ja.symm) (Ja '' physicalGreenCap d a Control.W)∧
      (∀j∈Icc (1:ℕ) M,F (criticalOrbit d D.Ca.a j)=criticalOrbit d D.Cb.a j)∧
      (∀t≥Control.δ,∀θ:ℝ,F (directPhysicalStrip hd D.Ca.a (t,θ))=directPhysicalStrip hd D.Cb.a (t,θ))∧
        (∀i,∀U:ℝ,phaseAngle U=phaseAngle (Ba i)→Lnd (finitePostcritical d D.Cb.a M)ᶜ
          (F∘highPhysicalArm hd D.Ca.a (Ja (x i)) Control.δ 0 U)
          (highPhysicalArm hd D.Cb.a (Jb (y i)) Control.δ 0 U))∧
        ∀i j,∀U V s s':ℝ,phaseAngle U=phaseAngle (Ba i)→phaseAngle V=phaseAngle (Ba j)→
          0<s→0<s'→Lnd (finitePostcritical d D.Cb.a M)ᶜ
          (F∘directPhysicalRankCap hd D.Ca.a (Ja (x i)) (Ja (x j)) U V s)
          (directPhysicalRankCap hd D.Cb.a (Jb (y i)) (Jb (y j)) U V s'):=by
  classical
  let K:=S.base.left.L
  let K':=S.base.right.L
  have hIa:Ja '' littleFill K=filledJuliaSet d D.Ca.a:=by simpa only[hJa] using D.Ca.Img
  have hIb:Jb '' littleFill K'=filledJuliaSet d D.Cb.a:=by simpa only[hJb] using D.Cb.Img
  have hJ0a:Ja 0=0:=(hJa 0).trans D.Ca.J0
  have hJ0b:Jb 0=0:=(hJb 0).trans D.Cb.J0
  have hCa:∀z∈D.Ca.V0,Ja ((criticalIter d a)^[n] z)=criticalIter d D.Ca.a (Ja z):=by
    intro z hz;simpa only[hJa] using D.Ca.Conj z hz
  have hCb:∀z∈D.Cb.V0,Jb ((criticalIter d b)^[n] z)=criticalIter d D.Cb.a (Jb z):=by
    intro z hz;simpa only[hJb] using D.Cb.Conj z hz
  have hKa:littleFill K⊆filledJuliaSet d a:=fun z hz=>littleCycle_subset_filled hn K
    (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hKb:littleFill K'⊆filledJuliaSet d b:=fun z hz=>littleCycle_subset_filled hn K'
    (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  obtain ⟨La,Lb,ba,bb,Ba,Bb,hLa,hLb,hEa,hEb,hDa,hDb,hPos,hFa,hFb,hLand,hLim,hMap,hCaps⟩:=
    actual_paired_original_rank_family hd hn ha hb D.Ca.ha.1 D.Cb.ha.1 K K' Ja Jb Q
      S.base.left.h0 S.base.right.h0 hJ0a hJ0b D.Ca.Vo D.Cb.Vo D.Ca.KV D.Cb.KV D.Ca.VU D.Cb.VU
      hCa hCb hIa hIb hα hβ hInfA hInfB x y A m q hx hy hA hB hSafeA hSafeB hq hPre hQ hRay hOuter
  have hJa':IsHomeomorph D.Ca.J:=by rw[←show (Ja:ℂ→ℂ)=D.Ca.J from funext hJa];exact Ja.isHomeomorph
  have hJb':IsHomeomorph D.Cb.J:=by rw[←show (Jb:ℂ→ℂ)=D.Cb.J from funext hJb];exact Jb.isHomeomorph
  have hPhase:∀i,phaseAngle (Ba i)=phaseAngle (Bb i):=
    actual_aligned_all_physical_rank_log_phases hd ha hb D P hAligned hJa' hJb' hα hβ
      (by simpa only[hJa] using hInfA) (by simpa only[hJb] using hInfB)
      (by simpa only[hJa] using hEa) (by simpa only[hJb] using hEb) x y A Ba Bb hx hy hA hB
      (fun i=>by simpa only[hJa] using (hLand i).1) (fun i=>by simpa only[hJb] using (hLand i).2)
      (fun i=>(hLim i).1) (fun i=>(hLim i).2)
  have hExistA(i:ι):∃r C:ℝ,0<r∧0≤C∧∀t∈Ioo 0 r,
      ‖La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)-(2*Real.pi*Ba i:ℝ)*I‖≤C*(La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)).re:=
    actual_chosen_real_cone hd hn (hq i) ha.1 D.Ca.ha.1 K Ja D.Ca.Vo D.Ca.KV D.Ca.VU hCa hIa hLa hEa
      (hx i) (hA i) (hPre i) (hLim i).1
  have hExistB(i:ι):∃r C:ℝ,0<r∧0≤C∧∀t∈Ioo 0 r,
      ‖Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)-(2*Real.pi*Bb i:ℝ)*I‖≤C*(Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)).re:=
    actual_chosen_real_cone hd hn (hq i) hb.1 D.Cb.ha.1 K' Jb D.Cb.Vo D.Cb.KV D.Cb.VU hCb hIb hLb hEb
      (hy i) (hB i) (hPre i) (hLim i).2
  choose ra CA hra hCA hConeA using hExistA
  choose rb CB hrb hCB hConeB using hExistB
  have hMa:=actual_model_selected_orbit_identity K Ja S.base.left.h0 hJ0a D.Ca.KV hCa
  have hMb:=actual_model_selected_orbit_identity K' Jb S.base.right.h0 hJ0b D.Cb.KV hCb
  refine ⟨Ba,Bb,hPhase,hLand,
    (fun i=>actual_real_log_gives_true_transfer hd hEa (hLim i).1),
    (fun i=>actual_real_log_gives_true_transfer hd hEb (hLim i).2),?_⟩
  exact actual_fixed_normalized_calibrated_rank_patch hd hn ha.1 hb.1 D.Ca.ha.1 D.Cb.ha.1 hKa hKb
    Ja Jb Q hIa hIb hQA hQB hQQ hCcap Control hMa hMb hQ hR hR1 hOuter hLa hLb hEa hEb
    (fun z hz=>(hPos z hz).1) (fun z hz=>(hPos z hz).2) x y A Ba Bb hA hB hSafeA hSafeB hRay
    (fun i=>(hLand i).1) (fun i=>(hLand i).2) (fun i=>(hLim i).1) (fun i=>(hLim i).2)
    ra rb CA CB hra hrb hCA hCB hConeA hConeB (fun i j=>hCaps i j 1 1 one_pos one_pos)
    hDa hDb hFa hFb i₀ hPhase hx hy

end GeneralMultibrot.ActualNormalizedFilledEnd
