/- Complete ORIGINAL grid pairing for one actual Q. Each left
channel is paired with the literal right selected MarkedStrip
having the same characteristic cuts and selected return-time
residue. Q carries the component via its finite cut graph and
literal sample mark; only the finite actual rank fiber is
transported. The E forward points are matched by landing
uniqueness of the true common ray, not a global dynamic relation
for Q. -/
module
public import GeneralMultibrot.ActualB13OriginalGridWithFullRawCuts
public import GeneralMultibrot.ActualB13OriginalMarkedRawFiberUnderGrid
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
open GeneralMultibrot.ActualCommonMarkedSectorTransfer GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot.ActualPhaseANestedRefinement
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

structure OriginalRankBandMate {d N:ℕ}{hd:2≤d}{a b:ℂ}{K:LittleReturn d a N}
    (K':LittleReturn d b N)(B:OriginalRawRankBand hd a K)(M:ℕ) where
  y:ℂ
  hA:B.A∈landingAngles d hd b y
  hB:B.B∈landingAngles d hd b y
  hAB:B.A<B.B
  hB1:B.B<B.A+1
  hH:0<B.H
  t:ℕ
  k:ℕ
  hk:k∈Icc (1:ℕ) M
  ht:t+1=N*k
  hm:B.m=N*B.n-t
  hW:B.W=rawSource hd a B.y B.A B.B B.H (N*B.n) t
  F:Set ℂ
  W:Set ℂ
  R:MarkedStrip hd b B.m y B.A B.B B.H F W
  hW':W=rawSource hd b y B.A B.B B.H (N*B.n) t
  hSub:range R.x⊆littleFill K'

theorem actual_marked_strip_period_cast_range {d m m':ℕ}{hd:2≤d}
    {a y:ℂ}{A B H:ℝ}{F W:Set ℂ}(he:m=m')
    (R:MarkedStrip hd a m y A B H F W):
    range ((he ▸ R:MarkedStrip hd a m' y A B H F W).x)=range R.x:=by
  subst m'
  rfl

theorem actual_original_rank_mate_fiber_image {d N:ℕ}{hd:2≤d}{a b:ℂ}
    {K:LittleReturn d a N}{K':LittleReturn d b N}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {B:OriginalRawRankBand hd a K}{M:ℕ}(C:OriginalRankBandMate K' B M)
    (Q:ℂ≃ₜℂ)(hRay:exactRayMark d hd a b B.cutPhases Q)
    {r:ℝ}(hr:0<r)(hrH:r≤B.H/(d:ℝ)^B.m)
    (hHigh:∀u:ℂ,‖u‖=1→∀s≥r,Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u s)
    (hMark:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (N*k))=criticalOrbit d b (N*k)):
    Q '' range B.R.x=range C.R.x:=by
  let S:MarkedStrip hd a (N*B.n-C.t) B.y B.A B.B B.H B.F B.W:=C.hm ▸ B.R
  let S':MarkedStrip hd b (N*B.n-C.t) C.y B.A B.B B.H C.F C.W:=C.hm ▸ C.R
  have hS:range S.x=range B.R.x:=actual_marked_strip_period_cast_range C.hm B.R
  have hS':range S'.x=range C.R.x:=actual_marked_strip_period_cast_range C.hm C.R
  have hR':exactRayMark d hd a b (pulledPhases d (N*B.n-C.t) (range (pairPhases B.A B.B))) Q:=by
    simpa only[OriginalRawRankBand.cutPhases,C.hm] using hRay
  have hRH':r≤B.H/(d:ℝ)^(N*B.n-C.t):=by rwa[←C.hm]
  have hSample:Q (criticalOrbit d a (C.t+1))=criticalOrbit d b (C.t+1):=by
    rw[C.ht];exact hMark C.k C.hk
  have h:=actual_original_marked_raw_fiber_under_grid hd ha.1 hb.1 C.hAB C.hB1 C.hH
    B.hA B.hB C.hA C.hB S S' C.hW C.hW' Q hR' hr hRH' hHigh hSample
  simpa only[hS,hS'] using h.2.2

theorem actual_paired_original_complete_registry {d N:ℕ}(hd:2≤d)(hN:0<N)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {K:LittleReturn d a N}{K':LittleReturn d b N}
    {ι:Type}{B:ι→OriginalRawRankBand hd a K}{S:OriginalForwardRankSeed hd a K}{M M':ℕ}
    (C:∀j,OriginalRankBandMate K' (B j) M')
    {x':ℂ}(hx':x'∈littleFill K')(hSeed:S.A∈landingAngles d hd b x')
    (G:OriginalGridRegistry B S M)(L:OriginalFullGrid B S M G)(Q:ℂ≃ₜℂ)
    (hRay:exactRayMark d hd a b (range L.u) Q)
    {r:ℝ}(hr:0<r)(hrH:∀j,r≤(B j).H/(d:ℝ)^(B j).m)
    (hHigh:∀u:ℂ,‖u‖=1→∀s≥r,Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u s)
    (hMark:∀k∈Icc (1:ℕ) M',Q (criticalOrbit d a (N*k))=criticalOrbit d b (N*k)):
    let y:=Q∘G.x
    (∀i,y i∈littleFill K')∧
    (∀i,G.A i∈landingAngles d hd b (y i))∧
    (∀i,y i∉positivePostcritical d b)∧
    (∀j,Q '' range (B j).R.x=range (C j).R.x)∧
    (∀j (v:(B j).pairs),(phaseAngle (G.A (Sum.inl ⟨j,v⟩)),y (Sum.inl ⟨j,v⟩))∈
      actualRayLandingPairs hd b (range (C j).R.x))∧
    (∀i:Fin M,y (Sum.inr i)=(criticalIter d b)^[N*i.val] x')∧
    ∀i,∀t:ℝ,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A i)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (G.A i)) t:=by
  intro y
  obtain ⟨hRaws,hCuts⟩:=actual_full_original_registry_ray_transport L Q hRay
  have hImg(j:ι):Q '' range (B j).R.x=range (C j).R.x:=
    actual_original_rank_mate_fiber_image ha hb (C j) Q (hCuts j) hr (hrH j) hHigh hMark
  have hL(i:OriginalGridIndex B M):G.A i∈landingAngles d hd b (y i):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (G.A i))) (𝓝[>]0) (𝓝 (Q (G.x i)))
    exact (Q.continuous.continuousAt.tendsto.comp (G.hLand i)).congr' (by
      filter_upwards[self_mem_nhdsWithin] with t ht
      exact hRaws i t ht)
  have hY(i:Fin M):y (Sum.inr i)=(criticalIter d b)^[N*i.val] x':=by
    have h:=image_ray_lands hd (globalChart d hd) hb.1 (norm_phaseAngle S.A) (N*i.val) hSeed
    have hPhase:phaseAngle (G.A (Sum.inr i))=(phaseAngle S.A)^(d^(N*i.val)):=by
      rw[G.forwardAngle,show (d:ℝ)^(N*i.val)*S.A=(d^(N*i.val):ℕ)*S.A by norm_cast,phaseAngle_pow]
    have hL':=hL (Sum.inr i)
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (G.A (Sum.inr i)))) _ _ at hL'
    rw[hPhase] at hL'
    exact tendsto_nhds_unique hL' (by simpa only[orbitPoint] using h)
  have hK(i:OriginalGridIndex B M):y i∈littleFill K':=by
    cases i with
    |inl w=>
      obtain ⟨j,v⟩:=w
      have hV:y (Sum.inl ⟨j,v⟩)∈range (C j).R.x:=by
        rw[←hImg]
        exact ⟨v.val.2,v.property.2.1,congrArg Q (G.rawVertex j v).symm⟩
      exact (C j).hSub hV
    |inr i=>
      rw[hY,Function.iterate_mul]
      exact (show MapsTo ((criticalIter d b)^[N]) (littleFill K') (littleFill K') from
        fun _ hz=>littleFill_return_invariant K' hz).iterate _ hx'
  have hSafe(i:OriginalGridIndex B M):y i∉positivePostcritical d b:=by
    have hP:=G.hPre i
    rw[Nat.mul_add,pow_add,pow_mul] at hP
    exact actual_eventual_landed_ray_avoids_full_orbit hd (Nat.mul_pos hN (G.hs i)) hb
      (norm_phaseAngle (G.A i)) hP (hL i)
  refine ⟨hK,hL,hSafe,hImg,?_,hY,hRaws⟩
  intro j v
  refine ⟨norm_phaseAngle _,?_,hL _⟩
  rw[←hImg]
  exact ⟨v.val.2,v.property.2.1,congrArg Q (G.rawVertex j v).symm⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
