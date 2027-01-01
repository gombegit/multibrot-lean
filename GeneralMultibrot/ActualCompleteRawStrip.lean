/-
Private general-degree Multibrot. Complete marked raw strip at every
physical residue of one actual satellite return: earlier zero-free
property is derived, actual degree-d boundary fiber is exhausted,
all actual incident rays are excluded, and each marked inward pair is
consecutive in the FULL global ray portrait.
-/
module
public import GeneralMultibrot.ActualRawEarlierZeroFree
public import GeneralMultibrot.ActualCriticalChildGapMark

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRawChildStrip GeneralMultibrot.ActualRawEarlierZeroFree
open GeneralMultibrot.ActualCriticalChildGapMark GeneralMultibrot.ActualNestedRawStripMarks
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualFixedPortraitTransitive
noncomputable section
namespace GeneralMultibrot.ActualCompleteRawStrip
set_option maxHeartbeats 2000000

/-- Actual strip marking with all side data usable by the inductive
old-star attachment theorem. `m` is the remaining absolute iterate
length, distinct from local degree d. -/
structure MarkedStrip {d:ℕ} (hd:2≤d) (c:ℂ) (m:ℕ) (q:ℂ) (A B H:ℝ)
    (C W:Set ℂ) where
  x:Fin d→ℂ
  L:Fin d→ℝ
  R:Fin d→ℝ
  injective_x:Injective x
  filled_capture:C⊆closure W
  boundary_fiber:range x={z|z∈closure W∧(criticalIter d c)^[m] z=q}
  filled_fiber:range x={z|z∈C∧(criticalIter d c)^[m] z=q}
  pair_gap:∀j,NextGap (landingAngles d hd c (x j)) (L j) (R j)∧R j<L j+1
  pair_power:∀j,((phaseAngle (L j))^(d^m)=phaseAngle A∧(phaseAngle (R j))^(d^m)=phaseAngle B)∨
    ((phaseAngle (L j))^(d^m)=phaseAngle B∧(phaseAngle (R j))^(d^m)=phaseAngle A)
  exact_source:W={z|greenPotential d c z<H/(d:ℝ)^m}∩⋂j,inside hd c (x j) (L j) (R j)
  disjoint_excluded:Pairwise (fun i j=>Disjoint (outside hd c (x i) (L i) (R i)) (outside hd c (x j) (L j) (R j)))
  puncture_inward:∀j,C\{x j}⊆inside hd c (x j) (L j) (R j)
  punctured_source:C\range x⊆W
  all_incident_avoid:∀j,∀θ∈landingAngles d hd c (x j),Disjoint (actualClosedRay hd c θ (x j)) W

/-- Actual complete residue strip from the true marked return and
its actual shortest characteristic pair. No prior strip degree,
critical-free premise, or intermediate survivor identity is needed. -/
theorem actual_complete_child_raw_strip {d n i:ℕ} (hd:2≤d) (hn:0<n) (hi:i<n)
    {c q a:ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ k:ℕ,0<k→k<n→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hq:q∈criticalIter d c '' littleFill L)
    (hNC:IsPreconnected ((criticalIter d c '' littleFill L)\{q}))
    {A B H:ℝ} (hAB:A<B) (hB1:B<A+1) (hH:0<H)
    (hA:A∈landingAngles d hd c q) (hB:B∈landingAngles d hd c q)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hAM:∀k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hFix:orbitPoint d c q n=q) (hRep:1<‖cycleMultiplier d c q n‖)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c q j),α∉Ioo A B)
    (hAvoid:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c q j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c q j))
        (connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ
          (physicalStrip hd c (1,(A+B)/2))))
    (hReg:q∉criticalValueSet d c (n-i))
    (hcV:c∈sectorBelow hd c A B H q)
    (haC:a∈((criticalIter d c)^[i+1] '' littleFill L))
    (ha:(criticalIter d c)^[n-i] a∈sectorBelow hd c A B H q) :
    let C:=(criticalIter d c)^[i+1] '' littleFill L
    let W:=connectedComponentIn (((criticalIter d c)^[n-i])⁻¹' (sectorBelow hd c A B H q)) a
    ∃ M:MarkedStrip hd c (n-i) q A B H C W,
      ∃ j:Fin d,M.x j=(criticalIter d c)^[i] q := by
  dsimp only
  let f:=criticalIter d c
  let K:=littleFill L
  let C:=f^[i+1] '' K
  let W:=connectedComponentIn (f^[n-i] ⁻¹' sectorBelow hd c A B H q) a
  have hA':Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hB':Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hZero:=actual_child_raw_no_earlier_zero hd hn hi hc L hU hVc hVb hVf hSkip h0 hq hNC hAB hB1 hH
    hA hB hAP hAM hFix hRep hEx hAvoid hReg hcV haC ha
  obtain ⟨hCapture,x,P,Q,hI,hF,hCF,hAng,hPow,hEq,hDis,hPunc⟩:=
    actual_child_phase_raw_strip hd hn hi hc L hU hVc hVb hVf hSkip h0 hq hNC hAB hB1 hH hA' hB' hReg hcV haC ha hZero
  have hXC(j:Fin d):x j∈C∧f^[n-i] (x j)=q:=by
    have e:x j∈range x:=mem_range_self j
    rw [hCF] at e;exact e
  have hXW(j:Fin d):x j∈closure W:=(hCapture (hXC j).1)
  have hKglob:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hn L
    (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hGlobal:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    have e:z∈f⁻¹' filledJuliaSet d c:=by change z∈criticalIter d c⁻¹' filledJuliaSet d c;rw [preimage_filledJuliaSet hd];exact hz
    exact e
  have hCG:C⊆filledJuliaSet d c:=image_subset_iff.mpr ((hGlobal.iterate (i+1)).comp hKglob)
  have hXK(j:Fin d):x j∈filledJuliaSet d c:=hCG (hXC j).1
  have hNo(j:Fin d):∀θ∈landingAngles d hd c (x j),Disjoint (actualClosedRay hd c θ (x j)) W:=by
    intro θ hθ
    exact all_incident_rays_avoid_raw_strip hd hc hAB hB1 hA hB
      (fun θ hθ=>hEx 0 θ (by simpa [orbitPoint] using hθ)) (hXC j).2 hθ H
  have hEqW:W={z|greenPotential d c z<H/(d:ℝ)^(n-i)}∩⋂j,inside hd c (x j) (P j) (Q j):=hEq
  have hGap(j:Fin d):NextGap (landingAngles d hd c (x j)) (P j) (Q j):=
    actual_raw_boundary_pair_consecutive hd hc (show 0<H/(d:ℝ)^(n-i) by positivity) hI hXW hXK hAng hEqW hNo j
  have hPuncW:C\range x⊆W:=by
    intro z hz
    rw [hEqW]
    refine ⟨?_,mem_iInter.2 fun j=>hPunc j ⟨hz.1,fun e=>hz.2 (e.symm ▸ mem_range_self j)⟩⟩
    change greenPotential d c z<H/(d:ℝ)^(n-i)
    rw [greenPotential_zero_of_mem_filled hd (hCG hz.1)];positivity
  let M:MarkedStrip hd c (n-i) q A B H C W:=
    ⟨x,P,Q,hI,hCapture,hF,hCF,fun j=>⟨hGap j,(hAng j).2.1⟩,hPow,hEqW,hDis,hPunc,hPuncW,hNo⟩
  refine ⟨M,?_⟩
  have hqC:f^[i] q∈C:=by
    obtain ⟨u,hu,he⟩:=hq
    change f u=q at he
    exact ⟨u,hu,by rw [iterate_succ_apply,he]⟩
  have hqF:f^[n-i] (f^[i] q)=q:=by
    rw [←iterate_add_apply,Nat.sub_add_cancel hi.le];exact hFix
  have hr:f^[i] q∈range x:=by rw [hCF];exact ⟨hqC,hqF⟩
  exact hr

end GeneralMultibrot.ActualCompleteRawStrip
