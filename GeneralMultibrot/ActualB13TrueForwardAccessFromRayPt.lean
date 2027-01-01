/- Genuine E access: from the OLD high point along a common
positive-height exterior path, down the actually selected NEW
ray to its divider, then through one simultaneously selected
physical proper terminal connector. All E_k are literal
polynomial iterates of this SAME path. -/
module
public import GeneralMultibrot.ActualB13FiniteAvoidingTerminalPath
public import GeneralMultibrot.ActualB13PhysicalCapFromRayPt
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
local notation "cat" => ActualB13LandedPathClass.join

def actualDirectHighAccessBridge {d:ℕ}(hd:2≤d)(c:ℂ)(A B h k:ℝ)(t:ℝ):ℂ:=
  directPhysicalStrip hd c ((1-t)*h+t*k,(1-t)*A+t*B)

theorem actual_direct_high_access_bridge_class {d N:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {A B h k:ℝ}(hh:0<h)(hk:0<k):
    FullPath (horizonPunctures d c N)ᶜ (directPhysicalStrip hd c (h,A)) (directPhysicalStrip hd c (k,B))
      (actualDirectHighAccessBridge hd c A B h k):=by
  let F:=fun t:ℝ=>((1-t)*h+t*k,(1-t)*A+t*B)
  have hFc:Continuous F:=by dsimp[F];fun_prop
  have hPos:∀t∈I₁,0<(F t).1:=by
    intro t ht
    dsimp[F]
    by_cases e:t=0
    · simp[e,hh]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hh.le)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm e)) hk)
  refine ⟨(continuousOn_directPhysicalStrip hd hc).comp hFc.continuousOn (fun t ht=>hPos t ht),?_,?_,?_⟩
  · intro t ht hBad
    have hz:=horizonPunctures_subset_filled hd hc hBad
    have h0:=greenPotential_zero_of_mem_filled hd hz
    have hE:greenPotential d c (actualDirectHighAccessBridge hd c A B h k t)=(F t).1:=
      directPhysicalStrip_green hd hc (hPos t ht)
    exact (hPos t ht).ne' (hE.symm.trans h0)
  · simp[actualDirectHighAccessBridge]
  · simp[actualDirectHighAccessBridge]

theorem actual_direct_down_access_to_preperiodic_divider {d N:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈RepellingInfinite d){m n:ℕ}(hn:0<n)
    (hper:(criticalIter d c)^[n] ((criticalIter d c)^[m] a)=(criticalIter d c)^[m] a)
    {A h:ℝ}(hA:A∈landingAngles d hd c a)(hh:0<h):
    FullPath (horizonPunctures d c N)ᶜ (directPhysicalStrip hd c (h,A)) a
      (fun t:ℝ=>directLandedPhysicalRay hd c a A ((1-t)*h)):=by
  let F:=fun t:ℝ=>(1-t)*h
  have hM:MapsTo F I₁ (Ico 0 (h+1)):=by
    intro t ht
    refine ⟨mul_nonneg (sub_nonneg.2 ht.2) hh.le,?_⟩
    exact (mul_le_of_le_one_left hh.le (by linarith[ht.1])).trans_lt (by linarith)
  have hC:Continuous F:=by dsimp[F];fun_prop
  refine ⟨(actual_direct_landed_ray_continuous hd hc.1 hA (by linarith:0<h+1)).comp hC.continuousOn hM,?_,?_,?_⟩
  · intro t ht
    by_cases e:t=1
    · simpa[e,directLandedPhysicalRay] using (actual_preperiodic_avoids_finite_horizon (N:=N) hc hn hper)
    · have hT:0<(1-t)*h:=mul_pos (sub_pos.2 (lt_of_le_of_ne ht.2 e)) hh
      intro hBad
      have hZ:=horizonPunctures_subset_filled hd hc.1 hBad
      have h0:=greenPotential_zero_of_mem_filled hd hZ
      simp only[directLandedPhysicalRay,hT.ne',if_false] at h0
      rw[directPhysicalStrip_green hd hc.1 hT] at h0
      exact hT.ne' h0
  · simp[directLandedPhysicalRay,hh.ne']
  · simp[directLandedPhysicalRay]

theorem actual_direct_genuine_forward_E_paths {d N:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈RepellingInfinite d){m n:ℕ}(hn:0<n)
    (hper:(criticalIter d c)^[n] ((criticalIter d c)^[m] a)=(criticalIter d c)^[m] a)
    {A B h k:ℝ}(hh:0<h)(hk:0<k)(hB:B∈landingAngles d hd c a)
    {g:ℝ→ℂ}(G:LandedPath (horizonPunctures d c N)ᶜ a (criticalOrbit d c 1) g):
    let γ:=cat (cat (actualDirectHighAccessBridge hd c A B h k)
      (fun t:ℝ=>directLandedPhysicalRay hd c a B ((1-t)*k))) g
    let E:=forwardAccess d c γ
    (∀j∈Icc (1:ℕ) N,LandedPath (finitePostcritical d c N)ᶜ
      (directPhysicalStrip hd c ((d:ℝ)^(j-1)*h,(d:ℝ)^(j-1)*A)) (criticalOrbit d c j) (E j))∧
    (∀j,1≤j→j<N→E (j+1)=criticalIter d c∘E j)∧
    ∀j,1≤j→j<N→Lnd (finitePostcritical d c N)ᶜ (criticalIter d c∘E j) (E (j+1)):=by
  intro γ E
  let O:=(horizonPunctures d c N)ᶜ
  let r:=actualDirectHighAccessBridge hd c A B h k
  let q:=fun t:ℝ=>directLandedPhysicalRay hd c a B ((1-t)*k)
  have P:FullPath O (directPhysicalStrip hd c (h,A)) a (cat r q):=
    (actual_direct_high_access_bridge_class hd hc.1 hh hk).cat
      (actual_direct_down_access_to_preperiodic_divider hd hc hn hper hB hk)
  have hγ:LandedPath O (directPhysicalStrip hd c (h,A)) (criticalOrbit d c 1) γ:=by
    refine ⟨join_continuous P.1 G.1 (P.2.2.2.trans G.2.2.1.symm),?_,?_,?_⟩
    · intro t ht
      change (if t≤1/2 then cat r q (2*t) else g (2*t-1))∈O
      split_ifs with e
      · exact P.2.1 ⟨by linarith[ht.1],by linarith⟩
      · exact G.2.1 ⟨by linarith,by linarith[ht.2]⟩
    · exact (join_zero _ _).trans P.2.2.1
    · exact (join_one _ _).trans G.2.2.2
  obtain ⟨hPath,hStep,hStepC⟩:=actual_forward_access_family hγ.1 hγ.2.1 hγ.2.2.1 hγ.2.2.2
  refine ⟨?_,hStep,hStepC⟩
  intro j hj
  simpa only [directPhysicalStrip_iterate hd hc.1 (q:=(h,A)) hh] using hPath j hj

end GeneralMultibrot.ActualNormalizedFilledEnd
