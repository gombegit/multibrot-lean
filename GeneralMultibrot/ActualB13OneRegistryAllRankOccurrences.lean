/- Source only. The actual first residue and every forward residue
are in the SAME pre-Q original rank grid. Paired base antecedents
then give all normalized rank occurrences by the actual return
ray-power equation. No need to pair Q dynamically on whole Julia. -/
module
public import GeneralMultibrot.ActualB13PairedBaseRankAntecedents
public import GeneralMultibrot.ActualB13ForwardRawModelOccurrence
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait (physicalFullPulledPhases)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalFullContinuum (actualRayLandingPairs)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000

theorem actual_one_registry_all_rank_occurrences
    {d N n M:ℕ}(hd:2≤d)(hN:0<N)(hn:0<n)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb Q:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {ι:Type}(R:ι→OriginalRawRankBand hd a S.base.left.L)
    (Seed:OriginalForwardRankSeed hd a S.base.left.L)
    (G:OriginalGridRegistry R Seed M)
    (j:Fin n→ι)
    (hm:∀i:Fin n,(R (j i)).m=N*n-(N*(i.val+1)-1))
    (hy:∀i:Fin n,(R (j i)).y=(R (j ⟨0,hn⟩)).y)
    {L:Set ℂ}(hF:∀i:Fin n,(R (j i)).F=(criticalIter d a)^[N*(i.val+1)] '' L)
    {Y:Set ℂ}(hY:Y⊆littleFill S.base.right.L)
    {x y:ℂ}{A B A' B' H H':ℝ}{Ka Kb Wa Wb:Set ℂ}
    (Ra:RawRankCensus hd C.Ca.a n x A B H Ka Wa)
    (Rb:RawRankCensus hd C.Cb.a n y A' B' H' Kb Wb)
    (hAB:A<B)(hBA:B<A+1)(hAB':A'<B')(hBA':B'<A'+1)
    (hPA:phaseAngle A=phaseAngle A')(hPB:phaseAngle B=phaseAngle B')
    (hPeriod:(criticalIter d C.Cb.a)^[n] y=y)
    (hA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (range (R (j ⟨0,hn⟩)).R.x)
      (C.Ca.J '' range (R (j ⟨0,hn⟩)).R.x))
    (hB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y (C.Cb.J '' Y))
    (hImgA:C.Ca.J '' range (R (j ⟨0,hn⟩)).R.x=range Ra.v)(hImgB:C.Cb.J '' Y=range Rb.v)
    (hQF:Q '' range (R (j ⟨0,hn⟩)).R.x=Y)
    (Ba:OriginalGridIndex R M→ℝ)
    (hLim:∀k,Tendsto (fun t:ℝ=>globalPhi d hd C.Ca.a
      (Ja (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A k)) t)))
      (𝓝[>]0) (𝓝 (phaseAngle (Ba k))))
    (hRay:∀k:OriginalGridIndex R M,∀t:ℝ,0<t→
      Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A k)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (G.A k)) t):
    ∃k:ℤ,A'=A+k∧B'=B+k ∧
      (∀v:Fin d,Rb.Uall v=Ra.Uall v+k∧Rb.Vall v=Ra.Vall v+k)∧
      ∀i:Fin n,∃L R':Fin d→OriginalGridIndex R M,
        (∀v:Fin d,Ja (G.x (L v))=(criticalIter d C.Ca.a)^[i.val] (Ra.v v)∧
          Jb (Q (G.x (L v)))=(criticalIter d C.Cb.a)^[i.val] (Rb.v v)∧
          phaseAngle ((d:ℝ)^i.val*Ra.Uall v)=phaseAngle (Ba (L v)))∧
        (∀v:Fin d,Ja (G.x (R' v))=(criticalIter d C.Ca.a)^[i.val] (Ra.w v)∧
          Jb (Q (G.x (R' v)))=(criticalIter d C.Cb.a)^[i.val] (Rb.w v)∧
          phaseAngle ((d:ℝ)^i.val*Ra.Vall v)=phaseAngle (Ba (R' v))):=by
  classical
  let j₀:=j ⟨0,hn⟩
  have hJAf:(Ja:ℂ→ℂ)=C.Ca.J:=funext hJa
  have hJBf:(Jb:ℂ→ℂ)=C.Cb.J:=funext hJb
  have hRay₀:∀u∈Prod.fst '' actualRayLandingPairs hd a (range (R j₀).R.x),∀t:ℝ,0<t→
      Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t:=by
    rintro u ⟨⟨u,z⟩,hz,rfl⟩ t ht
    let k:OriginalGridIndex R M:=Sum.inl ⟨j₀,⟨(u,z),hz⟩⟩
    have h:=hRay k t ht
    have he:phaseAngle (G.A k)=u:=G.rawPhase j₀ ⟨(u,z),hz⟩
    rwa[he] at h
  obtain ⟨k,hkA,hkB,hShift,hLeft,hRight⟩:=
    actual_paired_base_rank_antecedents hd hn ha hb C P hAligned
      (hJAf ▸ Ja.isHomeomorph) (hJBf ▸ Jb.isHomeomorph) hα hβ
      (by simpa only[hJa] using hInf) (by simpa only[hJb] using hInG) Q
      (R j₀).hSub hY Ra Rb hAB hBA hAB' hBA' hPA hPB hPeriod
      hA hB hImgA hImgB hQF hRay₀
  have hCa:∀z∈C.Ca.V0,Ja ((criticalIter d a)^[N] z)=criticalIter d C.Ca.a (Ja z):=by
    intro z hz;simpa only[hJa] using C.Ca.Conj z hz
  have hCb:∀z∈C.Cb.V0,Jb ((criticalIter d b)^[N] z)=criticalIter d C.Cb.a (Jb z):=by
    intro z hz;simpa only[hJb] using C.Cb.Conj z hz
  have hIa:Ja '' littleFill S.base.left.L=filledJuliaSet d C.Ca.a:=by simpa only[hJa] using C.Ca.Img
  have hIb:Jb '' littleFill S.base.right.L=filledJuliaSet d C.Cb.a:=by simpa only[hJb] using C.Cb.Img
  have hm₀:(R j₀).m=N*n-(N-1):=by simpa[j₀] using hm ⟨0,hn⟩
  have hF₀:(R j₀).F=(criticalIter d a)^[N] ''L:=by simpa[j₀] using hF ⟨0,hn⟩
  have hEntry(i:Fin n){u z x' y':ℂ}{A'':ℝ}
      (hz:(u,z)∈(R j₀).pairs)(hz':(u,Q z)∈actualRayLandingPairs hd b Y)
      (hx:C.Ca.J z=x')(hy':C.Cb.J (Q z)=y')
      (hla:A''∈landingAngles d hd C.Ca.a x')(hlb:A''∈landingAngles d hd C.Cb.a y')
      (hlima:Tendsto (fun t=>globalPhi d hd C.Ca.a
          (C.Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))) (𝓝[>]0) (𝓝 (phaseAngle A'')))
      (hlimb:Tendsto (fun t=>globalPhi d hd C.Cb.a
          (C.Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b u t))) (𝓝[>]0) (𝓝 (phaseAngle A''))):
      ∃e:OriginalGridIndex R M,
        Ja (G.x e)=(criticalIter d C.Ca.a)^[i.val] x'∧
        Jb (Q (G.x e))=(criticalIter d C.Cb.a)^[i.val] y'∧
        phaseAngle ((d:ℝ)^i.val*A'')=phaseAngle (Ba e):=
    actual_forward_raw_model_occurrence hN i.isLt ha.1 hb.1 C.Ca.ha.1 C.Cb.ha.1
      S.base.right.L R Seed G j₀ (j i) hm₀ (hm i) (hy i) hF₀ (hF i)
      Ja Jb Q C.Ca.Vo C.Cb.Vo C.Ca.KV C.Cb.KV hCa hCb hIa hIb
      Ba hLim hRay hz (hY hz'.2.1) ((hJa _).trans hx) ((hJb _).trans hy') hz'.2.2 hla hlb
      (by simpa only[hJa] using hlima) (by simpa only[hJb] using hlimb)
  refine ⟨k,hkA,hkB,hShift,?_⟩
  intro i
  have hL(v:Fin d):∃e:OriginalGridIndex R M,
      Ja (G.x e)=(criticalIter d C.Ca.a)^[i.val] (Ra.v v)∧
      Jb (Q (G.x e))=(criticalIter d C.Cb.a)^[i.val] (Rb.v v)∧
      phaseAngle ((d:ℝ)^i.val*Ra.Uall v)=phaseAngle (Ba e):=by
    obtain ⟨u,z,hz,hz',hx,hy',hlima,hlimb⟩:=hLeft v
    have hla:=Ra.vLand v
    have hlb:Ra.Uall v∈landingAngles d hd C.Cb.a (Rb.v v):=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (phaseAngle (Ra.Uall v))) _ _
      have hl:=Rb.vLand v
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (phaseAngle (Rb.Uall v))) _ _ at hl
      simpa only[(hShift v).1,phaseAngle_add_int] using hl
    exact hEntry i hz hz' hx hy' hla hlb hlima hlimb
  have hR(v:Fin d):∃e:OriginalGridIndex R M,
      Ja (G.x e)=(criticalIter d C.Ca.a)^[i.val] (Ra.w v)∧
      Jb (Q (G.x e))=(criticalIter d C.Cb.a)^[i.val] (Rb.w v)∧
      phaseAngle ((d:ℝ)^i.val*Ra.Vall v)=phaseAngle (Ba e):=by
    obtain ⟨u,z,hz,hz',hx,hy',hlima,hlimb⟩:=hRight v
    have hla:=Ra.wLand v
    have hlb:Ra.Vall v∈landingAngles d hd C.Cb.a (Rb.w v):=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (phaseAngle (Ra.Vall v))) _ _
      have hl:=Rb.wLand v
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (phaseAngle (Rb.Vall v))) _ _ at hl
      simpa only[(hShift v).2,phaseAngle_add_int] using hl
    exact hEntry i hz hz' hx hy' hla hlb hlima hlimb
  choose L hL using hL
  choose R' hR using hR
  exact ⟨L,R',hL,hR⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
