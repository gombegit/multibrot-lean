/- Exact finite ORIGINAL phase registry before selecting Q.
Each raw channel contributes EVERY actual landed ray of its entire
literal marked strip rank fiber, including intermediate preperiodic
vertices, and the terminal forward family is included with the
literal real phases d^(N*i) A (not independently rewrapped).
The two separate exponents are retained: original pulled-grid
depth and full N-relative logarithm envelope. No normalized
fiber comparison or arbitrary source ray family is used. -/
module
public import GeneralMultibrot.ActualB13OriginalRawFiberRayCensus
public import GeneralMultibrot.ActualB13EnlargeOriginalRankGrid
public import GeneralMultibrot.ActualB13RelativeLogPeriodEnvelope
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

/-- One actual ORIGINAL selected rank channel, with its literal
residual return and actual periodic divider ray pair. -/
structure OriginalRawRankBand {d N:ℕ}(hd:2≤d)(a:ℂ)(K:LittleReturn d a N) where
  n:ℕ
  hn:0<n
  m:ℕ
  hm:m≤N*n
  p:ℕ
  y:ℂ
  hy:ExactPeriodicPoint d a y p
  A:ℝ
  B:ℝ
  H:ℝ
  hA:A∈landingAngles d hd a y
  hB:B∈landingAngles d hd a y
  hNe:phaseAngle A≠phaseAngle B
  hFix:(phaseAngle A)^(d^(N*n))=phaseAngle A
  F:Set ℂ
  W:Set ℂ
  R:MarkedStrip hd a m y A B H F W
  hSub:range R.x⊆littleFill K

def OriginalRawRankBand.pairs {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    (B:OriginalRawRankBand hd a K):Set (ℂ × ℂ):=
  actualRayLandingPairs hd a (range B.R.x)

theorem OriginalRawRankBand.complete_data {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    (hN:0<N)(ha:a∈RepellingInfinite d)(B:OriginalRawRankBand hd a K):
    B.pairs.Finite∧B.pairs.Nonempty∧∀v∈B.pairs,
      v.1∈pulledPhases d B.m (dividingPhases d hd a (N*B.n))∧
      v.1^(d^(N*(B.n+B.n)))=v.1^(d^(N*B.n))∧
      v.2∈littleFill K∧v.2∉positivePostcritical d a:=by
  obtain ⟨hFin,hNe,hTwo,hAll,_⟩:=actual_original_raw_fiber_complete_ray_census hd
    (Nat.mul_pos hN B.hn) ha B.hy B.R B.hA B.hB B.hNe B.hFix
  refine ⟨hFin,hNe,?_⟩
  intro v hv
  have h:=hAll v hv
  have hGrid:v.1∈pulledPhases d B.m (dividingPhases d hd a (N*B.n)):=by
    refine ⟨hv.1,⟨?_,B.y,h.2.1,hTwo⟩⟩
    exact ⟨by simp[hv.1],by simpa using h.1.2⟩
  exact ⟨hGrid,actual_relative_log_period_from_original_envelope h.1 B.hm dvd_rfl,B.hSub hv.2.1,h.2.2⟩

/-- Fixed exact E seed: the genuine old periodic dividing vertex
with one actual full ray and period, in the same original fill. -/
structure OriginalForwardRankSeed {d N:ℕ}(hd:2≤d)(a:ℂ)(K:LittleReturn d a N) where
  q:ℕ
  hq:0<q
  x:ℂ
  A:ℝ
  hx:x∈littleFill K
  hA:A∈landingAngles d hd a x
  hTwo:(actualLandedPhases d hd a x).Nontrivial
  hFix:(phaseAngle A)^(d^(N*q))=phaseAngle A

theorem OriginalForwardRankSeed.forward_data {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    (hN:0<N)(ha:a∈RepellingInfinite d)(S:OriginalForwardRankSeed hd a K)(i:ℕ):
    let u:ℝ:=(d:ℝ)^(N*i)*S.A
    let x:ℂ:=(criticalIter d a)^[N*i] S.x
    u∈landingAngles d hd a x∧
      phaseAngle u∈pulledPhases d 0 (dividingPhases d hd a (N*S.q))∧
      (phaseAngle u)^(d^(N*(0+S.q)))=(phaseAngle u)^(d^(N*0))∧
      x∈littleFill K∧x∉positivePostcritical d a:=by
  intro u x
  have hQ:=Nat.mul_pos hN S.hq
  have he:phaseAngle u=(phaseAngle S.A)^(d^(N*i)):=by
    rw[show u=(d^(N*i):ℕ)*S.A by dsimp[u];norm_cast, phaseAngle_pow]
  have hL:u∈landingAngles d hd a x:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle u)) _ _
    rw[he]
    simpa only[x,orbitPoint] using image_ray_lands hd (globalChart d hd) ha.1
      (norm_phaseAngle S.A) (N*i) S.hA
  have hSeed:phaseAngle S.A∈dividingPhases d hd a (N*S.q):=
    ⟨⟨norm_phaseAngle S.A,by simpa using S.hFix⟩,S.x,⟨norm_phaseAngle S.A,S.hA⟩,S.hTwo⟩
  have hDiv:phaseAngle u∈dividingPhases d hd a (N*S.q):=by
    rw[he]
    have hF:∀k:ℕ,(phaseAngle S.A)^(d^k)∈dividingPhases d hd a (N*S.q):=by
      intro k
      induction k with
      |zero=>simpa using hSeed
      |succ k ih=>rw[pow_succ,pow_mul];exact dividing_forward hd hQ ha ih
    exact hF _
  have hPer:(phaseAngle u)^(d^(N*(0+S.q)))=(phaseAngle u)^(d^(N*0)):=by
    simpa using hDiv.1.2
  have hK:x∈littleFill K:=by
    rw[show x=(criticalIter d a)^[N*i] S.x by rfl,Function.iterate_mul]
    exact (show MapsTo ((criticalIter d a)^[N]) (littleFill K) (littleFill K) from
      fun _ hz=>littleFill_return_invariant K hz).iterate _ S.hx
  exact ⟨hL,⟨norm_phaseAngle u,by simpa using hDiv⟩,hPer,hK,
    actual_eventual_landed_ray_avoids_full_orbit hd hQ ha (norm_phaseAngle u) hDiv.1.2 hL⟩

def OriginalGridIndex {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    {ι:Type}(B:ι→OriginalRawRankBand hd a K)(M:ℕ):Type:=
  Sum (Σ j:ι, (B j).pairs) (Fin M)

/-- All physical raw ray occurrences and all literal E forward
occurrences in one finite original QC registry. Duplicates are
deliberately retained by the sigma/sum index so two distinct
raw channels with the same true ray stay separately labelled. -/
structure OriginalGridRegistry {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    {ι:Type}(B:ι→OriginalRawRankBand hd a K)(S:OriginalForwardRankSeed hd a K)(M:ℕ) where
  x:OriginalGridIndex B M→ℂ
  A:OriginalGridIndex B M→ℝ
  m:OriginalGridIndex B M→ℕ
  q:OriginalGridIndex B M→ℕ
  r:OriginalGridIndex B M→ℕ
  s:OriginalGridIndex B M→ℕ
  hq:∀i,0<q i
  hs:∀i,0<s i
  hGrid:∀i,phaseAngle (A i)∈pulledPhases d (m i) (dividingPhases d hd a (q i))
  hPre:∀i,(phaseAngle (A i))^(d^(N*(r i+s i)))=(phaseAngle (A i))^(d^(N*r i))
  hLand:∀i,A i∈landingAngles d hd a (x i)
  hFill:∀i,x i∈littleFill K
  hSafe:∀i,x i∉positivePostcritical d a
  rawVertex:∀j (v:(B j).pairs),x (Sum.inl ⟨j,v⟩)=v.val.2
  rawPhase:∀j (v:(B j).pairs),phaseAngle (A (Sum.inl ⟨j,v⟩))=v.val.1
  forwardVertex:∀i:Fin M,x (Sum.inr i)=(criticalIter d a)^[N*i.val] S.x
  forwardAngle:∀i:Fin M,A (Sum.inr i)=(d:ℝ)^(N*i.val)*S.A

/-- No arbitrary extra family: actual complete all-d rank fibers and
the exact forward E seed make the registry, with all raw phase
indices preserved literally. The finite type can immediately be
used in the true original QC selected-grid construction. -/
theorem actual_complete_original_grid_registry {d N:ℕ}(hd:2≤d)(hN:0<N)
    {a:ℂ}(ha:a∈RepellingInfinite d)(K:LittleReturn d a N){ι:Type}[Finite ι]
    (B:ι→OriginalRawRankBand hd a K)(S:OriginalForwardRankSeed hd a K)(M:ℕ):
    Finite (OriginalGridIndex B M)∧Nonempty (OriginalGridRegistry B S M):=by
  classical
  have hData(j:ι):=(B j).complete_data hN ha
  letI(j:ι):Finite ((B j).pairs):=(hData j).1
  have hFin:Finite (OriginalGridIndex B M):=by unfold OriginalGridIndex;infer_instance
  have hAngle(j:ι)(v:(B j).pairs):∃A:ℝ,phaseAngle A=v.val.1:=
    ActualCoLandingPeriod.exists_real_angle v.property.1
  let angle:∀j,(B j).pairs→ℝ:=fun j v=>Classical.choose (hAngle j v)
  have hang(j:ι)(v:(B j).pairs):phaseAngle (angle j v)=v.val.1:=
    Classical.choose_spec (hAngle j v)
  let x:OriginalGridIndex B M→ℂ
    | .inl ⟨_,v⟩=>v.val.2
    | .inr i=>(criticalIter d a)^[N*i.val] S.x
  let A:OriginalGridIndex B M→ℝ
    | .inl ⟨j,v⟩=>angle j v
    | .inr i=>(d:ℝ)^(N*i.val)*S.A
  let m:OriginalGridIndex B M→ℕ
    | .inl ⟨j,_⟩=>(B j).m
    | .inr _=>0
  let q:OriginalGridIndex B M→ℕ
    | .inl ⟨j,_⟩=>N*(B j).n
    | .inr _=>N*S.q
  let r:OriginalGridIndex B M→ℕ
    | .inl ⟨j,_⟩=>(B j).n
    | .inr _=>0
  let s:OriginalGridIndex B M→ℕ
    | .inl ⟨j,_⟩=>(B j).n
    | .inr _=>S.q
  have hAll(i:OriginalGridIndex B M):0<q i∧0<s i∧
      phaseAngle (A i)∈pulledPhases d (m i) (dividingPhases d hd a (q i))∧
      (phaseAngle (A i))^(d^(N*(r i+s i)))=(phaseAngle (A i))^(d^(N*r i))∧
      A i∈landingAngles d hd a (x i)∧x i∈littleFill K∧x i∉positivePostcritical d a:=by
    cases i with
    | inl w=>
      obtain ⟨j,v⟩:=w
      have h:=(hData j).2.2 v.val v.property
      refine ⟨Nat.mul_pos hN (B j).hn,(B j).hn,?_,?_,?_,h.2.2.1,h.2.2.2⟩
      · dsimp[A,m,q];rw[hang];exact h.1
      · dsimp[A,r,s];rw[hang];exact h.2.1
      · change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (angle j v))) _ _
        rw[hang];exact v.property.2.2
    | inr i=>
      have h:=S.forward_data hN ha i.val
      exact ⟨Nat.mul_pos hN S.hq,S.hq,h.2.1,h.2.2.1,h.1,h.2.2.2.1,h.2.2.2.2⟩
  refine ⟨hFin,⟨⟨x,A,m,q,r,s,fun i=>(hAll i).1,fun i=>(hAll i).2.1,
    fun i=>(hAll i).2.2.1,fun i=>(hAll i).2.2.2.1,fun i=>(hAll i).2.2.2.2.1,
    fun i=>(hAll i).2.2.2.2.2.1,fun i=>(hAll i).2.2.2.2.2.2,
    fun _ _=>rfl,hang,fun _=>rfl,fun _=>rfl⟩⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
