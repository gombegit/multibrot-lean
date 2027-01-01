/- RECONSTRUCTED AFTER CLOUD RECOVERY, unverified. Recover the actual
fixed-endpoint condensation of a skipped proper-trivial physical
gap into its own young disk. No permutation of end marks or class
proxy is used. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks
public import GeneralMultibrot.ActualPrimitiveTrivialGapCompression
public import GeneralMultibrot.ActualPrimitiveTrimmedEndGeometryChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function AffineMap
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualPrimitiveTrivialGapCompression
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveCoarseTrivialGap
set_option Elab.async false
set_option maxHeartbeats 2800000
local notation "I₀"=>unitInterval
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}
variable (D:PhysicalHoles U K)
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (Old:Set (Fin q)) {i:Fin q}(hY:i∉Old)
variable (E:ℂ≃ₜℂ)(he:E ''closedBall 0 1=K i)
variable (γ:C(I₀,ℂ))(hγ:∀t:I₀,t≠0→t≠1→γ t∈physicalDomain U K)
variable (h0:γ 0∈K i) (h1:γ 1∈K i)
variable (hT:PTriv (gapPath γ hγ))

include D H Ex hY he hγ h0 h1 hT in
theorem actual_trivial_gap_into_young_disk:
    ∃v:C(I₀,ℂ),(∀t,v t∈K i)∧
      GeneralMultibrot.RouteOrder.Hom (coarseDomain U K Old) {γ 0} {γ 1} γ v:=by
  classical
  let X:=coarseDomain U K Old
  have hX:IsOpen X:=D.openU.sdiff (isClosed_iUnion_of_finite
    fun j=>isClosed_iUnion_of_finite fun _ : j∈Old=>(D.compact j).isClosed)
  have hKX:K i⊆X:=young_inside_coarse Old D.sub D.disj hY
  have hInside:closedBall (0:ℂ) 1⊆E ⁻¹' X:=fun z hz=>hKX (he ▸ mem_image_of_mem E hz)
  obtain ⟨δ,hδ,hSub⟩:∃δ>0,thickening δ (closedBall (0:ℂ) 1)⊆E ⁻¹' X:=
    (isCompact_closedBall _ _).exists_thickening_subset_open (hX.preimage E.continuous) hInside
  let R:ℝ:=1+δ/2
  have hR:1<R:=by dsimp [R];linarith
  let V:=E ''ball 0 R
  have hVX:V⊆X:=by
    rintro z ⟨w,hw,rfl⟩
    apply hSub
    rw [thickening_closedBall hδ zero_le_one]
    exact mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hw).trans (by dsimp [R];linarith))
  have hVo:IsOpen V:=E.isOpenMap _ isOpen_ball
  have hKV:K i⊆V:=by rw [←he];exact image_mono (closedBall_subset_ball hR)
  let Y:=physicalDomain U K
  have hVN:V∈physicalF U K (some i):=hVo.mem_nhdsSet.2 hKV
  obtain ⟨e,hePos,heLow⟩:∃e>0,∀z∈S (h (some i)),z.im<e→P (some i) z∈V:=(H.af (some i)).low V hVN
  let b:Option (Fin q)→ℝ:=fun j=>if j=some i then e else 1
  have hb(j:Option (Fin q)):0<b j:=by by_cases hj:j=some i <;> simp [b,hj,hePos]
  obtain ⟨L,hL⟩:=actual_low_system_below D H Ex b hb
  have hLowV(z:Y)(hz:z∈O H L (some i)):(z:ℂ)∈V:=by
    obtain ⟨w,hw,hEq⟩:=hz
    rw [←hEq]
    have hA:L.k (some i)≤h (some i):=(L.half _).trans (half_le_self (H.pos _).le)
    exact heLow _ (S_mono hA hw) (hw.2.trans (by simpa [b] using hL (some i)))
  obtain ⟨hs,hf⟩:=actual_gap_low_tails Ex γ hγ (some i) (some i) h0 h1
  obtain ⟨_,G,hGp,hG0,hG1,⟨r,hr,hLw⟩,⟨s,hs,hHg⟩⟩:=
    actual_trivial_contraction H L (gapPath γ hγ) (some i) (some i)
      (hs _ (L.pos _)) (hf _ (L.pos _)) hT
  obtain ⟨B,hBX,hB0,hBends,hB1⟩:=actual_complete_gap_cutoff_homotopy
    (fine_subset_coarse Old) γ hγ ⟨hKX h0,hKX h1⟩ ⟨hKV h0,hKV h1⟩
    G hGp.continuous hG0 (fun t=>hLowV _ (hG1 t)) r s hr hs
    (fun u t ht=>hLowV _ (hLw u t ht)) (fun u t ht=>hLowV _ (hHg u t ht))
  let u:C(I₀,ℂ):=B.curry 1
  have hFirst:GeneralMultibrot.RouteOrder.Hom X {γ 0} {γ 1} γ u:=by
    have hh:=GeneralMultibrot.RouteOrder.Hom.of_map
      (S:=X) (B:={γ 0}) (B':={γ 1}) (H:=B) B.continuous
      (fun z=>hBX z.1 z.2) (fun t=>mem_singleton_iff.2 (hBends t).1)
      (fun t=>mem_singleton_iff.2 (hBends t).2)
    simpa only [hB0,show (fun y=>B (1,y))=(u:I₀→ℂ) from rfl] using hh
  let a:ℂ:=E.symm (γ 0)
  let c:ℂ:=E.symm (γ 1)
  have ha:a∈closedBall 0 1:=by
    obtain ⟨x,hx,hx'⟩:=he.symm ▸ h0
    change E.symm (γ 0)∈closedBall 0 1
    rw [←hx',E.symm_apply_apply]
    exact hx
  have hc:c∈closedBall 0 1:=by
    obtain ⟨x,hx,hx'⟩:=he.symm ▸ h1
    change E.symm (γ 1)∈closedBall 0 1
    rw [←hx',E.symm_apply_apply]
    exact hx
  let v:C(I₀,ℂ):=⟨fun t=>E (lineMap a c (t:ℝ)),by fun_prop⟩
  have hv(t:I₀):v t∈K i:=by
    rw [←he]
    exact mem_image_of_mem E ((convex_closedBall (0:ℂ) 1).segment_subset ha hc
      (lineMap_mem_segment ℝ a c t.2))
  let Q:I₀×I₀→ℂ:=fun j=>E (lineMap (E.symm (u j.2)) (lineMap a c (j.2:ℝ)) (j.1:ℝ))
  have hQc:Continuous Q:=by dsimp [Q];fun_prop
  have hQm(j:I₀×I₀):Q j∈X:=by
    apply hVX
    have hu:E.symm (u j.2)∈ball 0 R:=by
      obtain ⟨x,hx,hEq⟩:=hB1 j.2
      change E.symm (B (1,j.2))∈ball 0 R
      rw [←hEq,E.symm_apply_apply]
      exact hx
    have ha':lineMap a c (j.2:ℝ)∈ball 0 R:=closedBall_subset_ball hR
      ((convex_closedBall (0:ℂ) 1).segment_subset ha hc (lineMap_mem_segment ℝ a c j.2.2))
    exact mem_image_of_mem E ((convex_ball (0:ℂ) R).segment_subset hu ha'
      (lineMap_mem_segment ℝ _ _ j.1.2))
  have hU0:u 0=γ 0:=(hBends 1).1
  have hU1:u 1=γ 1:=(hBends 1).2
  have hQ0(t:I₀):Q (0,t)=u t:=by simp [Q]
  have hQ1(t:I₀):Q (1,t)=v t:=by simp [Q,v]
  have hQlo(t:I₀):Q (t,0)=γ 0:=by simp [Q,hU0,a]
  have hQhi(t:I₀):Q (t,1)=γ 1:=by simp [Q,hU1,c]
  have hSecond:GeneralMultibrot.RouteOrder.Hom X {γ 0} {γ 1} u v:=by
    have hh:=GeneralMultibrot.RouteOrder.Hom.of_map
      (S:=X) (B:={γ 0}) (B':={γ 1}) (H:=Q) hQc hQm
      (fun t=>mem_singleton_iff.2 (hQlo t)) (fun t=>mem_singleton_iff.2 (hQhi t))
    simpa only [hQ0,hQ1] using hh
  exact ⟨v,hv,hFirst.trans hSecond⟩
end GeneralMultibrot.ActualPrimitiveCoarseTrivialGap
