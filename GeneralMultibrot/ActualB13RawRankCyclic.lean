/- Reconstructed all-degree cyclic order of the complete physical
raw cap family. The two rays at one regular rank vertex separate
all nonadjacent candidate bands, so actual W cannot meet both sides.
Fresh verification required. -/
module
public import GeneralMultibrot.ActualB13RawRankCensus
public import GeneralMultibrot.ActualB13RawRankOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_raw_rank_cyclic_endpoint {d n:ℕ}(hd:2≤d)
    {c a:ℂ}(hc:c∈multibrotSet d){A B H:ℝ}{Q W:Set ℂ}
    (hH:0 < H)(hAB:A < B)(hB1:B < A+1)(hW:IsPreconnected W)
    (M:MarkedStrip hd c n a A B H Q W)(R:RawRankCensus hd c n a A B H Q W):
    ∀j:Fin d,R.w j=R.v ⟨(j.val+1)%d,Nat.mod_lt _ (by omega)⟩:=by
  let U:=R.Uall
  let V:=R.Vall
  let θ:=fun j:Fin d=>(U j+V j)/2
  let t:=H/(2*(d:ℝ)^n)
  have hD:0 < (d:ℝ)^n:=by positivity
  have ht:0 < t:=by dsimp[t];positivity
  have htH:t < H/(d:ℝ)^n:=by
    dsimp[t]
    rw[show H/(2*(d:ℝ)^n)=(H/2)/(d:ℝ)^n by field_simp]
    exact (div_lt_div_iff_of_pos_right hD).2 (half_lt_self hH)
  have hθ:∀j,U j < θ j∧θ j < V j:=fun j=>by constructor <;> dsimp[θ] <;> linarith[(R.bounds j).2.1]
  have hθW:∀j,physicalStrip hd c (t,θ j)∈W:=fun j=>R.band j
    ⟨(t,θ j),⟨⟨ht,htH⟩,hθ j⟩,rfl⟩
  have hθW':∀j,physicalStrip hd c (t,θ j+1)∈W:=by
    intro j
    have he:physicalStrip hd c (t,θ j+1)=physicalStrip hd c (t,θ j):=by
      simpa only[Int.cast_one] using physical_turn hd c t (θ j) (1:ℤ)
    rw[he];exact hθW j
  have hRange:range R.w⊆range R.v:=by rw[R.wFiber,R.vFiber]
  refine actual_rank_cyclic_order (show 0 < d by omega) hB1 R.bounds R.sorted R.separation hRange ?_
  intro i j hi x y hx hy hBad
  change x∈range θ at hx
  change y∈range θ∨y∈range (fun k=>θ k+1) at hy
  obtain ⟨k,hkx⟩:=hx
  have hxW:physicalStrip hd c (t,x)∈W:=hkx ▸ hθW k
  have hyW:physicalStrip hd c (t,y)∈W:=by
    rcases hy with ⟨l,hl⟩|⟨l,hl⟩
    · exact hl ▸ hθW l
    · exact hl ▸ hθW' l
  have hUL:U i∈landingAngles d hd c (R.v i):=R.vLand i
  have hVL:V j∈landingAngles d hd c (R.v i):=hi.symm ▸ R.wLand j
  have hxi:R.v i∈range M.x:=M.filled_fiber.symm ▸ (R.vFiber ▸ mem_range_self i)
  obtain ⟨k,hk⟩:=hxi
  have hOff:W⊆(actualClosedRay hd c (U i) (R.v i)∪actualClosedRay hd c (V j) (R.v i))ᶜ:=by
    intro z hz hbad
    rcases hbad with hbad|hbad
    · have hBad:z∈actualClosedRay hd c (U i) (M.x k):=by rw[hk];exact hbad
      exact disjoint_left.1 (M.all_incident_avoid k _ (hk.symm ▸ hUL)) hBad hz
    · have hBad:z∈actualClosedRay hd c (V j) (M.x k):=by rw[hk];exact hbad
      exact disjoint_left.1 (M.all_incident_avoid k _ (hk.symm ▸ hVL)) hBad hz
  have hUlim:Tendsto (fun s=>physicalStrip hd c (s,U i)) (𝓝[>]0) (𝓝 (R.v i)):=by
    simp only[physicalStrip_eq_angle_ray];exact hUL
  have hVlim:Tendsto (fun s=>physicalStrip hd c (s,V j)) (𝓝[>]0) (𝓝 (R.v i)):=by
    simp only[physicalStrip_eq_angle_ray];exact hVL
  rcases hBad with ⟨ha,hb,hc',he⟩|⟨ha,hb,hc',he⟩
  · exact actual_ray_pair_separates_angular_sides hd hc (ha.trans hb)
      (hc'.trans he) ⟨ha,hb⟩ ⟨hc',he⟩ ht ht hUlim hVlim hW hxW hyW hOff
  · have hOff':W⊆(actualClosedRay hd c (V j) (R.v i)∪actualClosedRay hd c (U i) (R.v i))ᶜ:=by
      rwa[union_comm]
    exact actual_ray_pair_separates_angular_sides hd hc (ha.trans hb)
      (hc'.trans he) ⟨ha,hb⟩ ⟨hc',he⟩ ht ht hVlim hUlim hW hxW hyW hOff'

/-- A selected target raw band has exactly the complete cyclically
labelled rank family, not just the d=2 extreme branch. -/
theorem actual_raw_rank_census_complete_caps {d n:ℕ}(hd:2≤d)
    {c a b:ℂ}(hc:c∈multibrotSet d){A B H:ℝ}{Q W:Set ℂ}
    (hH:0 < H)(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hReg:a∉criticalValueSet d c n)(ha:a∈Q)(haF:(criticalIter d c)^[n] a=a)
    (M:MarkedStrip hd c n a A B H Q W)
    (hW:W=connectedComponentIn (((criticalIter d c)^[n])⁻¹' sectorBelow hd c A B H a) b)
    (hNormalize:∀v∈Q,v≠a→∀θ∈landingAngles d hd c v,∃α:ℝ,
      α∈Ioo A B∧α∈landingAngles d hd c v∧phaseAngle α=phaseAngle θ):
    ∃R:RawRankCensus hd c n a A B H Q W,
      ∀j:Fin d,R.w j=R.v ⟨(j.val+1)%d,Nat.mod_lt _ (by omega)⟩:=by
  obtain ⟨R⟩:=actual_complete_raw_rank_census hd hc hH hAB hB1 hA hB hAP hBP hReg ha haF M hW hNormalize
  exact ⟨R,actual_raw_rank_cyclic_endpoint hd hc hH hAB hB1 (hW.symm ▸ isPreconnected_connectedComponentIn) M R⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
