/- The entire literal ordered forward physical rank bridge,
not only its endpoints, is the projection of one exact child
disk path. Complete bands use the same retained J and carry
their real rank order. This feeds the common F class recursion.
Source only. -/
module
public import GeneralMultibrot.ActualB13OneStepStableRankBridge
public import GeneralMultibrot.ActualB13NativeOmegaRankStep
public import GeneralMultibrot.ActualB13PhysicalRankChainClass
public import GeneralMultibrot.ActualB13PhysicalRayCapClass
@[expose] public section
noncomputable section
open Filter hiding join
open Set Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻" => ball (0:ℂ) 1
local notation "I₁" => Icc (0:ℝ) 1
local notation "I₀" => Ico (0:ℝ) 1
set_option maxHeartbeats 5000000

theorem actual_literal_forward_full_partial_parent_lift
    {d P e:ℕ}{hd:2≤d}{c a:ℂ}{b:ℕ}{B₀ m H₀ C:ℝ}
    {T:Tower hd c b B₀}(hc:c∈RepellingInfinite d)
    {n:ℕ}{i:Fin (T.p n)}(W₀:B8PhaseData T n i m H₀ C)(j:Fin (T.q n))
    {A B H:ℝ}{Q W:Set ℂ}(R:RawRankCensus hd c P a A B H Q W)
    (S₀:RelativePhysicalCapFamily (c:=c) hd W₀.A W₀.D W₀.p ((d:ℝ)^e/(d:ℝ)^P) d)
    (hAngles:∀i,S₀.U i=(d:ℝ)^e*R.Uall i∧S₀.V i=(d:ℝ)^e*R.Vall i)
    (hMarks:∀i,S₀.x i=(criticalIter d c)^[e] (R.v i)∧S₀.y i=(criticalIter d c)^[e] (R.w i))
    (hFirst:S₀.u ⟨0,by omega⟩=0)
    (k:Fin d)(z:ℂ)(α:ℝ){ζ:ℝ→ℂ}
    (hx:(criticalIter d c)^[e] z∈T.K (n+1) (T.child n i j))
    (hζm:MapsTo ζ I₀ 𝔻)(hζc:ContinuousOn ζ (Ioo 0 1))
    (hζ0:ζ 0=S₀.u k)(hζLim:Tendsto ζ (𝓝[>]0) (𝓝 (S₀.u k)))
    (hζP:∀t∈I₀,W₀.Φ (ζ t)=(criticalIter d c)^[e]
      (directPhysicalRankCap hd c (R.v k) z (R.Uall k) α (1/(d:ℝ)^P) t))
    (hLow:∀ε>0,∀ᶠ t in 𝓝[<]1,((W₀.g j).T (ζ t)).im<ε)
    (hLand:Tendsto (W₀.Φ∘ζ) (𝓝[<]1) (𝓝 ((criticalIter d c)^[e] z))):
    ∃η:ℝ→ℂ,FullPath 𝔻 (W₀.p 0) (W₀.D.ψ (W₀.A.H ((criticalIter d c)^[e] z))) η∧
      EqOn (W₀.σ∘η) ((criticalIter d c)^[e]∘actual_rank_partial_bridge R k z α (1/(d:ℝ)^P)) I₁:=by
  let Φ:=W₀.Φ
  let f:ℂ→ℂ:=(criticalIter d c)^[e]
  let s:ℝ:=1/(d:ℝ)^P
  have hs:0<s:=by positivity
  let g:=capChain 0 (rawCapPath S₀) k.val
  let h (j:ℕ):ℝ→ℂ:=if hj:j<d then directPhysicalRankCap hd c (R.v ⟨j,hj⟩)
    (R.w ⟨j,hj⟩) (R.Uall ⟨j,hj⟩) (R.Vall ⟨j,hj⟩) s else fun _=>a
  have hV0:rawCapVertex S₀ 0=0:=by simpa[rawCapVertex,show 0<d by omega] using hFirst
  have hVk:rawCapVertex S₀ k.val=S₀.u k:=by simp[rawCapVertex,k.isLt]
  have hg:FullPath 𝔻 0 (S₀.u k) g:=by
    have H:=actual_cap_chain_full_path (n:=k.val) (rawCapVertex S₀) (rawCapPath S₀)
      (actual_rawCapVertex_mem S₀ 0) (fun j hj=>actual_raw_cap_ordered_edge S₀ (hj.trans k.isLt))
    simpa[g,hV0,hVk] using H
  have hCap:∀j:Fin d,∀t∈I₁,Φ (S₀.cap j t)=f (h j.val t):=by
    intro j t ht
    have H:=actual_relative_raw_cap_projected_exact hd W₀.A W₀.D S₀ j ht
    change Φ (S₀.cap j t)=_ at H
    rw[actual_physicalRankCap_eq_direct,(hAngles j).1,(hAngles j).2,(hMarks j).1,(hMarks j).2] at H
    have he := actual_direct_physical_rank_cap_forward hd hc.1 (x:=R.v j) (y:=R.w j)
      (A:=R.Uall j) (B:=R.Vall j) hs e t ht
    rw [show (d:ℝ)^e*s = (d:ℝ)^e/(d:ℝ)^P by dsimp [s]; ring] at he
    simpa[h,j.isLt,f] using H.trans he.symm
  have hΦ0:Φ 0=f a:=by
    have H:=hCap ⟨0,by omega⟩ 0 zI
    rw[S₀.capStart,hFirst] at H
    simpa[h,f,R.v0,show 0<d by omega,directPhysicalRankCap] using H
  have hPrefix:∀r≤k.val,∀t∈I₁,Φ (capChain 0 (rawCapPath S₀) r t)=f (capChain a h r t):=by
    intro r
    induction r with
    | zero=>intro _ t ht;exact hΦ0
    | succ r ih=>
      intro hr t ht
      have hrD:r<d:=by have:=k.isLt;omega
      by_cases hT:t≤1/2
      · simp only[capChain,join,if_pos hT]
        exact ih (by omega) _ ⟨by linarith[ht.1],by linarith⟩
      · simp only[capChain,join,if_neg hT,rawCapPath,dif_pos hrD]
        exact hCap ⟨r,hrD⟩ _ ⟨by linarith[not_le.1 hT],by linarith[ht.2]⟩
  let β:=f∘actual_rank_partial_bridge R k z α s
  have hβ:∀t∈I₀,β t=join (Φ∘g) (Φ∘ζ) t:=by
    intro t ht
    by_cases hT:t≤1/2
    · simp only[β,actual_rank_partial_bridge,Function.comp_apply,join,if_pos hT]
      exact (hPrefix _ le_rfl _ ⟨by linarith[ht.1],by linarith⟩).symm
    · simp only[β,actual_rank_partial_bridge,Function.comp_apply,join,if_neg hT]
      exact (hζP _ ⟨by linarith[not_le.1 hT],by linarith[ht.2]⟩).symm
  have hβ1:β 1=f z:=by simp[β,actual_rank_partial_bridge,join_one,directPhysicalRankCap]

  let γ:ℝ→ℂ:=f∘directPhysicalRankCap hd c (R.v k) z (R.Uall k) α s
  have hγ0:γ 0=Φ (S₀.u k):=by
    have h:=hζP 0 ⟨le_rfl,zero_lt_one⟩
    rw[hζ0] at h
    exact h.symm
  have hγ1:γ 1=f z:=by simp[γ,directPhysicalRankCap]
  have hγL:Tendsto γ (𝓝[<]1) (𝓝 (f z)):=hLand.congr' (by
    filter_upwards[Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact hζP t ⟨ht.1.le,ht.2⟩)
  obtain ⟨η,hη,hProj⟩:=actual_rank_bridge_parent_normalized_lift hc W₀ S₀ hFirst k j hx
    hζc (hζm.mono_left Ioo_subset_Ico_self) hζLim hLow
    (fun t ht=>hζP t (Ioo_subset_Ico_self ht)) hγ0 hγ1 hγL
  refine ⟨η,hη,?_⟩
  intro t ht
  rw[hProj ht]
  change join (Φ∘g) γ t=β t
  by_cases hT:t≤1/2
  · simp only[join,if_pos hT,β,actual_rank_partial_bridge,Function.comp_apply]
    exact hPrefix _ le_rfl _ ⟨by linarith[ht.1],by linarith⟩
  · simp only[join,if_neg hT,β,actual_rank_partial_bridge,Function.comp_apply,γ]
    
end GeneralMultibrot.ActualNormalizedFilledEnd
