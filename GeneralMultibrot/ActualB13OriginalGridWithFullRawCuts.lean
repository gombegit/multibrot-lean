/- The actual selected raw component additionally needs all
absolute residual preimages of its two characteristic cut rays,
not just the rays which land at its own d selected rank vertices.
Adjoin those genuine finite full cut sets to the complete rank/E
registry, without treating the extra cut vertices as normalized
rank vertices. The same one original QC comparison therefore
carries both selected raw components and their full rank families. -/
module
public import GeneralMultibrot.ActualB13CompleteOriginalGridRegistry
public import GeneralMultibrot.ActualCommonMarkedSectorTransfer
public import GeneralMultibrot.ActualAKLSMarkedRayLift
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCommonMarkedSectorTransfer GeneralMultibrot.ActualAKLSMarkedRayLift
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

def OriginalRawRankBand.cutPhases {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    (B:OriginalRawRankBand hd a K):Set ℂ:=
  pulledPhases d B.m (range (pairPhases B.A B.B))

theorem OriginalRawRankBand.full_cut_data {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    (hN:0<N)(ha:a∈RepellingInfinite d)(B:OriginalRawRankBand hd a K):
    B.cutPhases.Finite∧B.cutPhases⊆pulledPhases d B.m (dividingPhases d hd a (N*B.n)):=by
  have hQ:=Nat.mul_pos hN B.hn
  have hμ:cycleMultiplier d a B.y B.p≠0:=
    norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ B.hy.periodic)).ne')
  have hA:phaseAngle B.A∈actualLandedPhases d hd a B.y:=⟨norm_phaseAngle _,B.hA⟩
  have hB:phaseAngle B.B∈actualLandedPhases d hd a B.y:=⟨norm_phaseAngle _,B.hB⟩
  have hTwo:(actualLandedPhases d hd a B.y).Nontrivial:=
    ⟨phaseAngle B.A,hA,phaseAngle B.B,hB,B.hNe⟩
  have hPair:range (pairPhases B.A B.B)⊆dividingPhases d hd a (N*B.n):=by
    rintro u ⟨i,rfl⟩
    have hL:pairPhases B.A B.B i∈actualLandedPhases d hd a B.y:=by
      by_cases hi:(i:ℕ)=0
      · simpa[pairPhases,hi] using hA
      · simpa[pairPhases,hi] using hB
    have hP:=periodic_anchor_forces_every_landing_phase hd ha.1 B.hy hμ hQ
      hA.1 hL.1 hA.2 hL.2 B.hFix
    exact ⟨⟨hL.1,by simpa using hP⟩,B.y,hL,hTwo⟩
  exact ⟨pulledPhases_finite hd (finite_range _),fun _ hu=>⟨hu.1,hPair hu.2⟩⟩

def OriginalFullGridIndex {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    {ι:Type}(B:ι→OriginalRawRankBand hd a K)(M:ℕ):Type:=
  Sum (OriginalGridIndex B M) (Σ j:ι,(B j).cutPhases)

structure OriginalFullGrid {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    {ι:Type}(B:ι→OriginalRawRankBand hd a K)(S:OriginalForwardRankSeed hd a K)(M:ℕ)
    (G:OriginalGridRegistry B S M) where
  u:OriginalFullGridIndex B M→ℂ
  m:OriginalFullGridIndex B M→ℕ
  q:OriginalFullGridIndex B M→ℕ
  hq:∀i,0<q i
  grid:∀i,u i∈pulledPhases d (m i) (dividingPhases d hd a (q i))
  rank:∀i,u (Sum.inl i)=phaseAngle (G.A i)
  cut:∀j (v:(B j).cutPhases),u (Sum.inr ⟨j,v⟩)=v.val

theorem actual_original_registry_with_full_raw_cuts {d N:ℕ}(hd:2≤d)(hN:0<N)
    {a:ℂ}(ha:a∈RepellingInfinite d)(K:LittleReturn d a N){ι:Type}[Finite ι]
    (B:ι→OriginalRawRankBand hd a K)(S:OriginalForwardRankSeed hd a K){M:ℕ}
    [Finite (OriginalGridIndex B M)](G:OriginalGridRegistry B S M):
    Finite (OriginalFullGridIndex B M)∧Nonempty (OriginalFullGrid B S M G):=by
  classical
  letI(j:ι):Finite ((B j).cutPhases):=((B j).full_cut_data hN ha).1
  have hFin:Finite (OriginalFullGridIndex B M):=by unfold OriginalFullGridIndex;infer_instance
  let u:OriginalFullGridIndex B M→ℂ := fun
    | .inl i => phaseAngle (G.A i)
    | .inr ⟨_,v⟩ => v.val
  let m:OriginalFullGridIndex B M→ℕ := fun
    | .inl i => G.m i
    | .inr ⟨j,_⟩ => (B j).m
  let q:OriginalFullGridIndex B M→ℕ := fun
    | .inl i => G.q i
    | .inr ⟨j,_⟩ => N*(B j).n
  have hAll(i:OriginalFullGridIndex B M):0<q i∧u i∈pulledPhases d (m i) (dividingPhases d hd a (q i)):=by
    cases i with
    |inl i=>exact ⟨G.hq i,G.hGrid i⟩
    |inr w=>
      obtain ⟨j,v⟩:=w
      exact ⟨Nat.mul_pos hN (B j).hn,((B j).full_cut_data hN ha).2 v.property⟩
  exact ⟨hFin,⟨⟨u,m,q,fun i=>(hAll i).1,fun i=>(hAll i).2,fun _=>rfl,fun _ _=>rfl⟩⟩⟩

theorem OriginalFullGrid.rank_range_subset {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    {ι:Type}{B:ι→OriginalRawRankBand hd a K}{S:OriginalForwardRankSeed hd a K}{M:ℕ}
    {G:OriginalGridRegistry B S M}(L:OriginalFullGrid B S M G):
    range (phaseAngle∘G.A)⊆range L.u:=by
  rintro v ⟨i,rfl⟩
  exact ⟨Sum.inl i,L.rank i⟩

theorem OriginalFullGrid.full_cut_subset {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    {ι:Type}{B:ι→OriginalRawRankBand hd a K}{S:OriginalForwardRankSeed hd a K}{M:ℕ}
    {G:OriginalGridRegistry B S M}(L:OriginalFullGrid B S M G)(j:ι):
    (B j).cutPhases⊆range L.u:=by
  intro v hv
  exact ⟨Sum.inr ⟨j,⟨v,hv⟩⟩,L.cut j ⟨v,hv⟩⟩

theorem actual_full_original_registry_ray_transport {d N:ℕ}{hd:2≤d}{a b:ℂ}{K:LittleReturn d a N}
    {ι:Type}{B:ι→OriginalRawRankBand hd a K}{S:OriginalForwardRankSeed hd a K}{M:ℕ}
    {G:OriginalGridRegistry B S M}(L:OriginalFullGrid B S M G)(Q:ℂ≃ₜℂ)
    (hRay:exactRayMark d hd a b (range L.u) Q):
    (∀i,∀t:ℝ,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A i)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (G.A i)) t)∧
    ∀j,exactRayMark d hd a b (B j).cutPhases Q:=by
  exact ⟨fun i t ht=>hRay _ (L.rank_range_subset (mem_range_self i)) t ht,
    fun j u hu=>hRay u (L.full_cut_subset j hu)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
