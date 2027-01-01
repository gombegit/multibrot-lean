/- The actual E seed's genuine original marked ray generates
the complete finite forward access family in BOTH same fixed
prefix charts. Original real phase multiplies by d^(N*i),
model real phase by d^i, with the exact true transferred phase
limit retained. These entries can be adjoined to the finite
raw-rank dictionary before choosing the one original Q.
No normalized angular matching is assumed. -/
module
public import GeneralMultibrot.ActualB13HybridForwardRayDictionary
public import GeneralMultibrot.ActualB13RelativeLogPeriodEnvelope
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000

theorem actual_forward_E_true_original_family {d N q:ℕ}(hd:2≤d)(hN:0<N)(hq:0<q)
    {a b a₀ b₀ x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (ha₀:a₀∈multibrotSet d)(hb₀:b₀∈multibrotSet d)
    (K:LittleReturn d a N)(K':LittleReturn d b N)
    (Ja Jb:ℂ≃ₜℂ){Va Vb:Set ℂ}(hVa:IsOpen Va)(hVb:IsOpen Vb)
    (hKa:littleFill K⊆Va)(hKb:littleFill K'⊆Vb)
    (hCa:∀z∈Va,Ja ((criticalIter d a)^[N] z)=criticalIter d a₀ (Ja z))
    (hCb:∀z∈Vb,Jb ((criticalIter d b)^[N] z)=criticalIter d b₀ (Jb z))
    (hIa:Ja '' littleFill K=filledJuliaSet d a₀)(hIb:Jb '' littleFill K'=filledJuliaSet d b₀)
    (hx:x∈littleFill K)(hy:y∈littleFill K')
    {A B:ℝ}(hA:A∈landingAngles d hd a x)(hA':A∈landingAngles d hd b y)
    (hB:B∈landingAngles d hd a₀ (Ja x))(hB':B∈landingAngles d hd b₀ (Jb y))
    (hPhaseA:Tendsto (fun t=>globalPhi d hd a₀ (Ja
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) t))) (𝓝[>]0) (𝓝 (phaseAngle B)))
    (hPhaseB:Tendsto (fun t=>globalPhi d hd b₀ (Jb
      (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle A) t))) (𝓝[>]0) (𝓝 (phaseAngle B)))
    (hPer:(phaseAngle A)^(d^(N*q))=phaseAngle A):
    ∀i:ℕ,
      let xa:=(criticalIter d a)^[N*i] x
      let yb:=(criticalIter d b)^[N*i] y
      let U:ℝ:=(d:ℝ)^(N*i)*A
      let V:ℝ:=(d:ℝ)^i*B
      xa∈littleFill K∧yb∈littleFill K'∧
      xa∉positivePostcritical d a∧yb∉positivePostcritical d b∧
      Ja xa=(criticalIter d a₀)^[i] (Ja x)∧Jb yb=(criticalIter d b₀)^[i] (Jb y)∧
      U∈landingAngles d hd a xa∧U∈landingAngles d hd b yb∧
      V∈landingAngles d hd a₀ (Ja xa)∧V∈landingAngles d hd b₀ (Jb yb)∧
      (phaseAngle U)^(d^(N*(0+q)))=(phaseAngle U)^(d^(N*0))∧
      Tendsto (fun t=>globalPhi d hd a₀ (Ja
        (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle U) t))) (𝓝[>]0) (𝓝 (phaseAngle V))∧
      Tendsto (fun t=>globalPhi d hd b₀ (Jb
        (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle U) t))) (𝓝[>]0) (𝓝 (phaseAngle V)):=by
  intro i xa yb U V
  obtain ⟨haK,haJ,haRay,haModel,haLim⟩:=actual_hybrid_forward_ray_dictionary hd hN ha.1 ha₀ K Ja
    hVa hKa hCa hIa hx (norm_phaseAngle A) (norm_phaseAngle B) hA hB hPhaseA i
  obtain ⟨hbK,hbJ,hbRay,hbModel,hbLim⟩:=actual_hybrid_forward_ray_dictionary hd hN hb.1 hb₀ K' Jb
    hVb hKb hCb hIb hy (norm_phaseAngle A) (norm_phaseAngle B) hA' hB' hPhaseB i
  have hU:phaseAngle U=(phaseAngle A)^(d^(N*i)):=by
    rw[show U=(d^(N*i):ℕ)*A by dsimp[U];norm_cast,phaseAngle_pow]
  have hV:phaseAngle V=(phaseAngle B)^(d^i):=by
    rw[show V=(d^i:ℕ)*B by dsimp[V];norm_cast,phaseAngle_pow]
  have hUPer:(phaseAngle U)^(d^(N*q))=phaseAngle U:=by
    rw[hU,←pow_mul,Nat.mul_comm,pow_mul,hPer]
  have haU:U∈landingAngles d hd a xa:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle U)) _ _
    rw[hU]
    simpa only[xa,Function.iterate_mul] using haRay
  have hbU:U∈landingAngles d hd b yb:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle U)) _ _
    rw[hU]
    simpa only[yb,Function.iterate_mul] using hbRay
  have haSafe:xa∉positivePostcritical d a:=
    actual_eventual_landed_ray_avoids_full_orbit (m:=0) hd (Nat.mul_pos hN hq) ha (norm_phaseAngle U)
      (by simpa only[pow_zero,pow_one] using hUPer) haU
  have hbSafe:yb∉positivePostcritical d b:=
    actual_eventual_landed_ray_avoids_full_orbit (m:=0) hd (Nat.mul_pos hN hq) hb (norm_phaseAngle U)
      (by simpa only[pow_zero,pow_one] using hUPer) hbU
  refine ⟨?_,?_,haSafe,hbSafe,?_,?_,haU,hbU,?_,?_,?_,?_,?_⟩
  · simpa only[xa,Function.iterate_mul] using haK
  · simpa only[yb,Function.iterate_mul] using hbK
  · simpa only[xa,Function.iterate_mul] using haJ
  · simpa only[yb,Function.iterate_mul] using hbJ
  · change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a₀ (phaseAngle V)) _ _
    rw[hV]
    simpa only[xa,Function.iterate_mul] using haModel
  · change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b₀ (phaseAngle V)) _ _
    rw[hV]
    simpa only[yb,Function.iterate_mul] using hbModel
  · simpa only[Nat.zero_add,Nat.mul_zero,pow_zero,pow_one] using hUPer
  · rw[hU,hV];exact haLim
  · rw[hU,hV];exact hbLim

end GeneralMultibrot.ActualNormalizedFilledEnd
