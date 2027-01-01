/- Source-only. Every forward endpoint of the retained base rank
has its original antecedent in the ACTUAL indexed residue band,
not just the distinguished periodic reserved ray. This uses the
literal return exponent N*n−(N*(i+1)−1). -/
module
public import GeneralMultibrot.ActualB13CompleteOriginalGridRegistry
public import GeneralMultibrot.ActualB13HybridForwardRayDictionary
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

/-- Genuine full phase family from the same original vertex and ray.
The identity of the two MarkedStrip target vertices and the full
physical phase fills is retained from the original paired-stage
constructor. -/
theorem actual_every_raw_pair_forward_occurs
    {d N n i:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    (hN:0<N)(hi:i<n)
    (hc:a∈multibrotSet d)
    (B₀ Bᵢ:OriginalRawRankBand hd a K)
    (hM₀:B₀.m=N*n-(N-1))
    (hMᵢ:Bᵢ.m=N*n-(N*(i+1)-1))
    (hY:Bᵢ.y=B₀.y)
    {L:Set ℂ}
    (hF₀:B₀.F=(criticalIter d a)^[N] '' L)
    (hFᵢ:Bᵢ.F=(criticalIter d a)^[N*(i+1)] '' L)
    {u z:ℂ}(hPair:(u,z)∈B₀.pairs):
    (u^(d^(N*i)),(criticalIter d a)^[N*i] z)∈Bᵢ.pairs:=by
  let f:=criticalIter d a
  have hz:z∈B₀.F∧f^[B₀.m] z=B₀.y:=by
    have he:z∈range B₀.R.x:=hPair.2.1
    rw[B₀.R.filled_fiber] at he
    exact he
  have hTill:N*(i+1)≤N*n:=Nat.mul_le_mul_left N (by omega)
  have hNn:N≤N*n:=by
    have :=Nat.mul_le_mul_left N (show 1≤n by omega)
    simpa using this
  have hSum:Bᵢ.m+N*i=B₀.m:=by
    rw[hMᵢ,hM₀,Nat.mul_succ]
    rw[Nat.mul_succ] at hTill
    omega
  have hzF:f^[N*i] z∈Bᵢ.F:=by
    have hZ:z∈f^[N] '' L:=hF₀ ▸ hz.1
    obtain ⟨w,hw,rfl⟩:=hZ
    rw[hFᵢ]
    refine ⟨w,hw,?_⟩
    rw[Nat.mul_succ,iterate_add_apply]
  have hfiber:f^[Bᵢ.m] (f^[N*i] z)=Bᵢ.y:=by
    rw[←iterate_add_apply,hSum, hz.2,hY]
  refine ⟨by simp[hPair.1],?_,?_⟩
  · rw[Bᵢ.R.filled_fiber]
    exact ⟨hzF,hfiber⟩
  · simpa only[orbitPoint] using image_ray_lands hd (globalChart d hd) hc
      hPair.1 (N*i) hPair.2.2

end GeneralMultibrot.ActualNormalizedFilledEnd
