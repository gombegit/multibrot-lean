/-
Actual thin obstructions: full inverse bushes containing the entire
critical orbit and the two distinct old beta-preimages in distinct
physical attachment sectors. This avoids an unproved claim that two
arbitrary extreme d-ary ends share a vertex.
-/
module
public import GeneralMultibrot.ActualDLIteratedAttachment
public import GeneralMultibrot.ActualDLThinMarkedSectors
public import GeneralMultibrot.ActualDLAllInversePetals
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLIteratedAttachment GeneralMultibrot.ActualDLThinMarkedSectors
open GeneralMultibrot.ActualDLCompactInverseChain GeneralMultibrot.ActualDLDisjointAttachmentSectors
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualDLAllInversePetals GeneralMultibrot.ActualInverseSectorEveryVertex
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLThinObstacles
set_option maxHeartbeats 1600000

/-- Entire backward bush, not a selected artificial branch. Every
true critical-value-containing full inverse of an invariant compact
connected full bush is connected, with genuine eventual attachments. -/
theorem actual_whole_backward_bush_attached {d p N:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈multibrotSet d)(hReg:∀r:ℕ,(criticalIter d c)^[r] c≠a)
    (hN:0<N)(hper:ExactPeriodicPoint d c a p)(hMu:cycleMultiplier d c a p≠0)
    {A:ℝ}(hA:A∈landingAngles d hd c a)(hAP:(phaseAngle A)^(d^N)=phaseAngle A)
    {E:Set ℂ}(hE:IsCompact E)(hEc:IsConnected E)(hEf:IsPreconnected Eᶜ)(hEn:E.Nontrivial)
    (hEG:E⊆filledJuliaSet d c)(hEM:MapsTo (criticalIter d c) E E)(hCE:c∈E)
    (hAtt:AttachedMarked hd c a E):
    ∀t:ℕ,let K:=((criticalIter d c)^[t])⁻¹'E
      IsCompact K∧IsConnected K∧IsPreconnected Kᶜ∧K.Nontrivial∧K⊆filledJuliaSet d c∧
      c∈K∧AttachedMarked hd c a K:=by
  let f:=criticalIter d c
  intro t
  induction t with
  | zero=>simpa only[iterate_zero,preimage_id] using ⟨hE,hEc,hEf,hEn,hEG,hCE,hAtt⟩
  | succ t ih=>
    let K:=(f^[t])⁻¹'E
    obtain ⟨hK,hKc,hKf,hKn,hKG,hCK,hKA⟩:=ih
    have h0:f 0∈K:=by rw[show f 0=c from criticalIter_zero (by omega:0<d) c];exact hCK
    have hEq:connectedComponentIn (f⁻¹'K) 0=f⁻¹'K:=
      (actual_one_step_fine_island_shape hd c hK hKc hKf hKn h0).1 hCK
    obtain ⟨hLc,hLp,hLf,hLn,hLG,hLA⟩:=actual_iterate_component_marked_attachment hd hN hc hReg hper hMu hA hAP
      hK hKc hKf hKn hKG hKA 1 0 (by simpa only[iterate_one] using h0)
    simp only[iterate_one] at hLc hLp hLf hLn hLG hLA
    change IsCompact (connectedComponentIn (f⁻¹'K) 0) at hLc
    change IsConnected (connectedComponentIn (f⁻¹'K) 0) at hLp
    change IsPreconnected (connectedComponentIn (f⁻¹'K) 0)ᶜ at hLf
    change (connectedComponentIn (f⁻¹'K) 0).Nontrivial at hLn
    change connectedComponentIn (f⁻¹'K) 0⊆filledJuliaSet d c at hLG
    change AttachedMarked hd c a (connectedComponentIn (f⁻¹'K) 0) at hLA
    rw[hEq] at hLc hLp hLf hLn hLG hLA
    have hcK:c∈f⁻¹'K:=by change f^[t] (f c)∈E;rw[←iterate_succ_apply];exact (hEM.iterate (t+1)) hCE
    change IsCompact ((f^[t+1])⁻¹'E)∧_
    rw[iterate_succ,preimage_comp]
    exact ⟨hLc,hLp,hLf,hLn,hLG,hcK,hLA⟩

/-- Distinct points mapping to an outside point of the full bush
are separated by different actual attaching-sector vertices of the
whole one-step inverse bush. The attachment follows c-free inverse
sectors and uses no quadratic extreme-ray coincidence. -/
theorem actual_two_inverse_outside_attachments {d:ℕ}{hd:2≤d}{c a b u v:ℂ}
    (hc:c∈multibrotSet d)(hReg:∀r:ℕ,(criticalIter d c)^[r] c≠a)
    {E:Set ℂ}(hCE:c∈E)(hEG:E⊆filledJuliaSet d c)(hAtt:AttachedMarked hd c a E)
    (hb:b∈filledJuliaSet d c\E)(hu:criticalIter d c u=b)(hv:criticalIter d c v=b)(huv:u≠v):
    ∃R S:RaySector hd c,R.x≠S.x∧R.x∈(criticalIter d c)⁻¹'E∧S.x∈(criticalIter d c)⁻¹'E∧
      u∈R.reg∧v∈S.reg∧Disjoint R.reg S.reg∧Disjoint ((criticalIter d c)⁻¹'E) R.reg∧
      Disjoint ((criticalIter d c)⁻¹'E) S.reg:=by
  obtain ⟨P,hx,⟨m,hm⟩,hbP,hDis,hClose⟩:=hAtt b hb
  have hxc:P.x≠c:=fun h=>hReg m ((congrArg ((criticalIter d c)^[m]) h.symm).trans hm)
  have hcCl:c∉closure P.reg:=by
    intro h;have he:c∈closure P.reg∩E:=⟨h,hCE⟩;rw[hClose] at he;exact hxc (mem_singleton_iff.1 he).symm
  have hcOpp:c∈P.opp.reg:=by rw[P.opp_eq hc];exact hcCl
  have hEop:E⊆closure P.opp.reg:=by
    have hL:Tendsto (fun t=>physicalStrip hd c (t,P.A)) (𝓝[>] 0) (𝓝 P.x):=by simp only[physicalStrip_eq_angle_ray];exact P.Al
    have hR:Tendsto (fun t=>physicalStrip hd c (t,P.B)) (𝓝[>] 0) (𝓝 P.x):=by simp only[physicalStrip_eq_angle_ray];exact P.Bl
    have hLine:=actual_closed_pair_line hd hc hL hR
    have hOpp:P.opp.reg=outside hd c P.x P.A P.B:=opposite_sector_eq hd c P.x P.A P.B
    have hTwo:=dynamical_ray_pair_two_components hd hc P.AB P.B1 hL hR
    intro z hz
    by_cases he:z=P.x
    · rw[he];exact pair_landing_in_sector_closure hd hc P.opp.AB P.opp.B1 P.opp.Al P.opp.Bl
    have hCut:z∉cut hd c P.x P.A P.B:=fun h=>he (mem_singleton_iff.1 (hLine.2 ▸ (show z∈filledJuliaSet d c∩cut hd c P.x P.A P.B from ⟨hEG hz,h⟩)))
    have hBoth:z∈P.reg∪outside hd c P.x P.A P.B:=hTwo.2.2.2.1.symm ▸ hCut
    rw[hOpp]
    exact subset_closure (hBoth.resolve_left (fun h=>disjoint_left.1 hDis hz h))
  have hbOut:b∉closure P.opp.reg:=by
    intro h
    have hbP':b∈P.reg:=hbP
    have hOpp':P.opp.reg=(closure P.reg)ᶜ:=P.opp_eq hc
    have huO:IsOpen P.reg:=isOpen_iff_mem_nhds.2 fun z hz=>by
      have hL:Tendsto (fun t=>physicalStrip hd c (t,P.A)) (𝓝[>] 0) (𝓝 P.x):=by simp only[physicalStrip_eq_angle_ray];exact P.Al
      have hR:Tendsto (fun t=>physicalStrip hd c (t,P.B)) (𝓝[>] 0) (𝓝 P.x):=by simp only[physicalStrip_eq_angle_ray];exact P.Bl
      exact (actual_closed_pair_line hd hc hL hR).1.isOpen_compl.connectedComponentIn.mem_nhds hz
    obtain ⟨z,hzP,hzOpp⟩:=mem_closure_iff.1 h P.reg huO hbP'
    exact (hOpp' ▸ hzOpp) (subset_closure hzP)
  obtain ⟨x,y,A,B,C,D,hne,hxE,hyE,hAB,hB1,hCD,hD1,hA,hB,hC,hD,huR,hvS,hRS,hER,hES,_,_⟩:=
    actual_two_old_preimages_separate_thin_child hd hc hu hv huv hxc P.opp.AB P.opp.B1 P.opp.Al P.opp.Bl hcOpp hbOut rfl hx hEop
  exact ⟨⟨x,A,B,hAB,hB1,hA,hB⟩,⟨y,C,D,hCD,hD1,hC,hD⟩,hne,hxE,hyE,huR,hvS,hRS,hER,hES⟩

end GeneralMultibrot.ActualDLThinObstacles
