/- One original finite marked physical parameter comparison and
the SAME two genuine normalized parent hybrid charts transport
the entire actual indexed preperiodic rank-cap family, retaining
its literal real labels in both model logarithms. No normalized
parameter indistinguishability and no map of arbitrary little
Julia continua by the comparison are used. -/
module
public import GeneralMultibrot.ActualB13PairedNormalizedSelectedCaps
public import GeneralMultibrot.ActualB13NormalizedCapHeights
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000

theorem actual_direct_landed_ray_from_positive_motion {d:ℕ}(hd:2≤d){a b x y:ℂ}
    {A:ℝ}(Q:ℂ≃ₜℂ)(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hRay:∀t:ℝ,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle A) t):
    ∀t≥0,Q (directLandedPhysicalRay hd a x A t)=directLandedPhysicalRay hd b y A t:=by
  have H:Tendsto (fun t:ℝ=>Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) t)) (𝓝[>]0) (𝓝 y):=
    hB.congr' (by filter_upwards[self_mem_nhdsWithin] with t ht;exact (hRay t ht).symm)
  have H':Tendsto (fun t:ℝ=>Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) t)) (𝓝[>]0) (𝓝 (Q x)):=
    Q.continuous.continuousAt.tendsto.comp hA
  have hX:Q x=y:=tendsto_nhds_unique H' H
  intro t ht
  rcases ht.eq_or_lt with h0|hpos
  · subst t
    simpa[directLandedPhysicalRay] using hX
  · simpa[directLandedPhysicalRay,directPhysicalStrip,hpos.ne'] using hRay t hpos

theorem actual_paired_original_rank_family {d n M:ℕ}(hd:2≤d)(hn:0<n)
    {a b a₀ b₀:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (ha₀:a₀∈multibrotSet d)(hb₀:b₀∈multibrotSet d)
    (K:LittleReturn d a n)(K':LittleReturn d b n)
    (Ja Jb Q:ℂ≃ₜℂ)
    (hZero:(0:ℂ)∈littleFill K)(hZero':(0:ℂ)∈littleFill K')
    (hJa0:Ja 0=0)(hJb0:Jb 0=0)
    {Va Vb:Set ℂ}(hVao:IsOpen Va)(hVbo:IsOpen Vb)
    (hKa:littleFill K⊆Va)(hKb:littleFill K'⊆Vb)
    (hUa:Va⊆K.U)(hUb:Vb⊆K'.U)
    (hCa:∀z∈Va,Ja ((criticalIter d a)^[n] z)=criticalIter d a₀ (Ja z))
    (hCb:∀z∈Vb,Jb ((criticalIter d b)^[n] z)=criticalIter d b₀ (Jb z))
    (hIa:Ja '' littleFill K=filledJuliaSet d a₀)(hIb:Jb '' littleFill K'=filledJuliaSet d b₀)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hFa:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hFb:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {ι:Type*}(x y:ι→ℂ)(A:ι→ℝ)(m q:ι→ℕ)
    (hx:∀i,x i∈littleFill K)(hy:∀i,y i∈littleFill K')
    (hA:∀i,A i∈landingAngles d hd a (x i))(hA':∀i,A i∈landingAngles d hd b (y i))
    (hSafe:∀i,x i∉positivePostcritical d a)(hSafe':∀i,y i∉positivePostcritical d b)
    (hq:∀i,0<q i)
    (hPre:∀i,(phaseAngle (A i))^(d^(n*(m i+q i)))=(phaseAngle (A i))^(d^(n*m i)))
    (hQ:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (n*k))=criticalOrbit d b (n*k))
    (hRays:∀i,∀t:ℝ,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (A i)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (A i)) t)
    {H:ℝ}(hOuter:∀t≥H,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ)):
    ∃La Lb:ℂ→ℂ,∃ba bb:ℂ,∃Ba Bb:ι→ℝ,
      ContinuousOn La exteriorLogHalf∧ContinuousOn Lb exteriorLogHalf∧
      (∀z∈exteriorLogHalf,exp (La z)=globalPhi d hd a₀ (Ja (globalChi d hd a (exp z))))∧
      (∀z∈exteriorLogHalf,exp (Lb z)=globalPhi d hd b₀ (Jb (globalChi d hd b (exp z))))∧
      (∀z∈exteriorLogHalf,La (z+2*(Real.pi:ℂ)*I)=La z+2*(Real.pi:ℂ)*I)∧
      (∀z∈exteriorLogHalf,Lb (z+2*(Real.pi:ℂ)*I)=Lb z+2*(Real.pi:ℂ)*I)∧
      (∀z∈exteriorLogHalf,0<(La z).re∧0<(Lb z).re)∧
      Tendsto (fun z=>La z-z) (comap re atTop) (𝓝 ba)∧
      Tendsto (fun z=>Lb z-z) (comap re atTop) (𝓝 bb)∧
      (∀i,Ba i∈landingAngles d hd a₀ (Ja (x i))∧Bb i∈landingAngles d hd b₀ (Jb (y i)))∧
      (∀i,Tendsto (fun t:ℝ=>La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)) (𝓝[>]0)
        (𝓝 ((2*Real.pi*Ba i:ℝ)*I))∧
        Tendsto (fun t:ℝ=>Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)) (𝓝[>]0)
        (𝓝 ((2*Real.pi*Bb i:ℝ)*I)))∧
      MapsTo (Jb∘Q∘Ja.symm) (finitePostcritical d a₀ M)ᶜ (finitePostcritical d b₀ M)ᶜ∧
      (∀i j,∀s s':ℝ,0<s→0<s'→Lnd (finitePostcritical d b₀ M)ᶜ
        ((Jb∘Q∘Ja.symm)∘directPhysicalRankCap hd a₀ (Ja (x i)) (Ja (x j)) (Ba i) (Ba j) s)
        (directPhysicalRankCap hd b₀ (Jb (y i)) (Jb (y j)) (Bb i) (Bb j) s')):=by
  obtain ⟨La,ba,Ba,hLa,hEa,hDa,hPa,hLFa,hBa,hLia,hCapA⟩:=
    actual_common_rank_cap_classes hd hn ha.1 ha₀ K Ja hVao hKa hUa hCa hIa hα hFa
      x A m q hx hA hq hPre
  obtain ⟨Lb,bb,Bb,hLb,hEb,hDb,hPb,hLFb,hBb,hLib,hCapB⟩:=
    actual_common_rank_cap_classes hd hn hb.1 hb₀ K' Jb hVbo hKb hUb hCb hIb hβ hFb
      y A m q hy hA' hq hPre
  have hMa:=actual_model_selected_orbit_identity K Ja hZero hJa0 hKa hCa
  have hMb:=actual_model_selected_orbit_identity K' Jb hZero' hJb0 hKb hCb
  have hSa(i:ι):Ja (x i)∉positivePostcritical d a₀:=(actual_model_return_marks_avoid hn Ja hMa).1 _ (hSafe i)
  have hSb(i:ι):Jb (y i)∉positivePostcritical d b₀:=(actual_model_return_marks_avoid hn Jb hMb).1 _ (hSafe' i)
  have hG:=actual_paired_model_selected_only_punctures Ja Jb Q (fun k _=>hMa k) (fun k _=>hMb k) hQ
  have hR(i:ι):∀t≥0,Q (directLandedPhysicalRay hd a (x i) (A i) t)=
    directLandedPhysicalRay hd b (y i) (A i) t:=actual_direct_landed_ray_from_positive_motion hd Q
      (hA i) (hA' i) (hRays i)
  refine ⟨La,Lb,ba,bb,Ba,Bb,hLa,hLb,hEa,hEb,hDa,hDb,fun z hz=>⟨hPa z hz,hPb z hz⟩,
    hLFa,hLFb,fun i=>⟨hBa i,hBb i⟩,fun i=>⟨hLia i,hLib i⟩,hG,?_⟩
  intro i j s s' hs hs'
  have hC:=actual_paired_normalized_selected_rank_cap_classes hd hn ha hb Ja Jb Q hMa hMb hQ
    (hA i) (hA j) (hA' i) (hA' j) (hSafe i) (hSafe j) (hSafe' i) (hSafe' j)
    (hR i) (hR j) hOuter (hCapA i j (hSa i)) (hCapB i j (hSb i))
  exact actual_normalized_paired_cap_heights hd ha₀ hb₀ hs hs' (hBa i) (hBa j) (hBb i) (hBb j)
    (hSa i) (hSa j) (hSb i) (hSb j) (Jb∘Q∘Ja.symm)
    (Jb.continuous.comp (Q.continuous.comp Ja.symm.continuous)) hG hC

end GeneralMultibrot.ActualNormalizedFilledEnd
