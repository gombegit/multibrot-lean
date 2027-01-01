/- Consolidated unbuilt narrow connectivity sources, original drafts and SHA preserved. -/
module
public import GeneralMultibrot.ActualNarrowCopyLocus
public import GeneralMultibrot.PreperiodicParameterLanding
public import GeneralMultibrot.ActualNarrowPhysicalChain
public import GeneralMultibrot.ActualNarrowExteriorCombined
public import GeneralMultibrot.ActualNarrowGateCore
public import GeneralMultibrot.ActualNarrowSourceClosedGraph
public import GeneralMultibrot.ActualNarrowSourceOpenPersistence
public import GeneralMultibrot.ActualNarrowCopyCutConnectivity
public import GeneralMultibrot.ActualFiniteAffineGapCoverage
public import GeneralMultibrot.ActualFiniteGapDensity
public import GeneralMultibrot.ActualFiniteSelectedWords
public import GeneralMultibrot.ActualFullWakeNarrowReturn
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)

section PartActualNarrowExteriorChartAgreement
/- The canonical normalized exterior chart is not an additional
restriction on the actual narrow-copy definition: all verified
exterior data over the same parameterPhi give identical rays,
cuts, wakes, and narrow-copy loci. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualParameterSectorSeparation
namespace GeneralMultibrot.ActualNarrowExteriorChartAgreement
set_option maxHeartbeats 1200000

theorem actual_exterior_ray_data_agree {d:ℕ}(hd:2 ≤ d)(E E':ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hE':∀c,E'.chart c=parameterPhi d hd c)
    {u:ℂ}(hu:‖u‖=1){t:ℝ}(ht:0<t):
    ParameterRaysCore.rayPt E u t=ParameterRaysCore.rayPt E' u t:=by
  have hS:ParameterRaysCore.rayPt E u t ∈ E'.chart.source:=by
    rw [E'.source_eq];exact rayPt_not_mem hd E hu ht
  have hS':ParameterRaysCore.rayPt E' u t ∈ E'.chart.source:=by
    rw [E'.source_eq];exact rayPt_not_mem hd E' hu ht
  apply E'.chart.injOn hS hS'
  calc E'.chart (ParameterRaysCore.rayPt E u t)=E.chart (ParameterRaysCore.rayPt E u t):=
         (hE' _).trans (hE _).symm
       _=E'.chart (ParameterRaysCore.rayPt E' u t):=by rw [chart_rayPt hd E hu ht,chart_rayPt hd E' hu ht]

theorem actual_parameter_strip_data_agree {d:ℕ}(hd:2 ≤ d)(E E':ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hE':∀c,E'.chart c=parameterPhi d hd c)
    {t θ:ℝ}(ht:0<t):parameterStrip E (t,θ)=parameterStrip E' (t,θ):=by
  rw [parameterStrip_as_ray hd E,parameterStrip_as_ray hd E',strip_zero_phaseAngle]
  exact actual_exterior_ray_data_agree hd E E' hE hE' (norm_phaseAngle θ) (div_pos ht (by positivity))

theorem actual_closed_ray_data_agree {d:ℕ}(hd:2 ≤ d)(E E':ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hE':∀c,E'.chart c=parameterPhi d hd c)
    (θ:ℝ)(r:ℂ):actualClosedParameterRay E θ r=actualClosedParameterRay E' θ r:=by
  rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E',strip_zero_phaseAngle]
  ext z
  constructor <;> intro h
  · rcases h with h|⟨t,ht,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨t,ht,(actual_exterior_ray_data_agree hd E E' hE hE' (norm_phaseAngle θ) ht).symm⟩
  · rcases h with h|⟨t,ht,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨t,ht,actual_exterior_ray_data_agree hd E E' hE hE' (norm_phaseAngle θ) ht⟩

theorem actual_narrow_locus_data_agree {d:ℕ}(hd:2 ≤ d)(E E':ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hE':∀c,E'.chart c=parameterPhi d hd c)
    (n:ℕ)(A B:ℝ)(r:ℂ):
    actualNarrowCopy hd E n A B r=actualNarrowCopy hd E' n A B r:=by
  unfold actualNarrowCopy Wake Cut
  rw [actual_closed_ray_data_agree hd E E' hE hE' A r,
    actual_closed_ray_data_agree hd E E' hE hE' B r,
    actual_parameter_strip_data_agree hd E E' hE hE' (t:=1) (θ:=(A+B)/2) one_pos]

end GeneralMultibrot.ActualNarrowExteriorChartAgreement
end PartActualNarrowExteriorChartAgreement

section PartActualNarrowRetainedBoundaryPhase
/- A genuine narrow-copy survivor whose critical orbit hits the
raw boundary has a true external parameter ray at an allowed
finite endpoint followed by the extreme digit forever. No
regularity of the full old-mark fiber and no connectedness of
the copy is assumed. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowAllowedDigits
open GeneralMultibrot.ActualNarrowFixedStrips GeneralMultibrot.ActualNarrowIteratedCore
open GeneralMultibrot.ActualNarrowBoundaryArm GeneralMultibrot.ActualLandingLiftSurjective
open GeneralMultibrot.ActualNarrowWordGap GeneralMultibrot.ActualNarrowAngularIteration
open GeneralMultibrot.ActualNarrowWordPreperiod GeneralMultibrot.ActualNarrowExtremeDigits
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.PostcriticalPhaseCorrespondence
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualSectorSample
namespace GeneralMultibrot.ActualNarrowRetainedBoundaryPhase
set_option maxHeartbeats 2500000

/-- A true dynamic ray at the next actual orbit state, with angle
in the inner characteristic interval, has a lifted phase at each
preceding actual interior narrow-puzzle point, and that phase is
one of the literal selected affine digits. -/
theorem actual_selected_predecessor {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){jA jB:ℤ}
    (hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    {x y:ℂ}(hy:y ∈ narrowPuzzle hd c n A B)(hyx:(criticalIter d c)^[n] y=x)
    {θ:ℝ}(hθ:θ ∈ Ioo A B)
    (hLand:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 x)):
    ∃j ∈ allowedDigits hd c n A B jA jB,
      Tendsto (fun t=>physicalStrip hd c (t,(θ+j)/(d:ℝ)^n)) (𝓝[>]0) (𝓝 y):=by
  let D:ℝ:=(d:ℝ)^n
  let W:=narrowPuzzle hd c n A B
  have hD:0<D:=by positivity
  have hLd:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>]0) (𝓝 x):=by
    simpa only [physicalStrip_eq_angle_ray] using hLand
  obtain ⟨u,hu,huPow,huL⟩:=actual_landing_lift_surjective hd G.hc (norm_phaseAngle θ) hLd hyx
  obtain ⟨b,hb⟩:=exists_real_angle hu
  obtain ⟨k,hkA,hk1⟩:=normalize_angle_interval A b
  let γ:=b+k
  have hγu:phaseAngle γ=u:=((phaseAngle_eq_iff).2 ⟨k,rfl⟩).trans hb
  have hγL:Tendsto (fun t=>physicalStrip hd c (t,γ)) (𝓝[>]0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray,hγu];exact huL
  have hWopen:IsOpen W:=by
    rw [show W=narrowPuzzle hd c n A B from rfl,actual_narrow_puzzle_eq_raw_component hd G.hc G.hAB G.hB1 G.hA G.hB G.hAP]
    exact ((actual_truncated_sector_jordan_domain hd G.hc one_pos G.hAB G.hB1 G.landingA G.landingB).isOpen.preimage (return_continuous d c n)).connectedComponentIn
  have hNear:=hγL.eventually (hWopen.mem_nhds hy)
  have hSmall:∀ᶠ s:ℝ in 𝓝[>] 0,s ∈ Ioo 0 (1/D):=Ioo_mem_nhdsGT (one_div_pos.mpr hD)
  obtain ⟨s,hs,hsW⟩:=(hSmall.and hNear).exists
  have hsR:physicalStrip hd c (s,γ) ∈ sectorBelow hd c A B 1 q:=by
    change physicalStrip hd c (s,γ) ∈ narrowPuzzle hd c n A B at hsW
    rw [Gate.narrowPuzzle_eq G] at hsW
    exact Gate.first_core_in_sector G hsW
  obtain ⟨_,_,hDis,_,hLeft,hRight⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  have hγA:A<γ:=by
    apply lt_of_le_of_ne hkA
    intro he
    have hRay:physicalStrip hd c (s,γ) ∈ actualClosedRay hd c A q:=by
      have he':γ=A:=he.symm
      rw [he']
      exact ⟨s,hs.1.le,by simp [completedRay,extendLanding,hs.1]⟩
    exact connectedComponentIn_subset _ _ hsR.1 (Or.inl hRay)
  have hγB:γ<B:=by
    by_contra! h
    rcases h.lt_or_eq with hb|he
    · have hAngle:γ ∈ Ioo B (A+1):=⟨hb,hk1⟩
      exact disjoint_left.1 hDis hsR.1 (hRight ⟨(s,γ),⟨hs.1,hAngle⟩,rfl⟩)
    · have hRay:physicalStrip hd c (s,γ) ∈ actualClosedRay hd c B q:=by
        rw [he];exact ⟨s,hs.1.le,by simp [completedRay,extendLanding,hs.1]⟩
      exact connectedComponentIn_subset _ _ hsR.1 (Or.inr hRay)
  have hγPow:phaseAngle (D*γ)=phaseAngle θ:=by
    rw [show D=(d^n:ℕ) by simp [D],phaseAngle_pow,hγu];exact huPow
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hγPow
  have hjA':(jA:ℝ)-1<j:=by change D*A=A+jA at hjA;linarith [mul_lt_mul_of_pos_left hγA hD,hθ.2,G.hB1]
  have hjB':(j:ℝ)<jB+1:=by change D*B=B+jB at hjB;linarith [mul_lt_mul_of_pos_left hγB hD,hθ.1,G.hB1]
  have hJ:j ∈ Icc jA jB:=by
    have hA:(jA-1:ℤ)<j:=by exact_mod_cast hjA'
    have hB:j<jB+1:=by exact_mod_cast hjB'
    exact ⟨by omega,by omega⟩
  have hs':D*s ∈ Ioo 0 1:=⟨mul_pos hD hs.1,by simpa [mul_comm] using (lt_div_iff₀ hD).1 hs.2⟩
  have hS:D*s/D=s:=by field_simp
  have hγEq:(θ+(j:ℝ))/D=γ:=(div_eq_iff hD.ne').2 (by linarith [hj])
  have hsW':physicalStrip hd c (D*s/D,(θ+j)/D) ∈ W:=by rw [hS,hγEq];exact hsW
  exact ⟨j,⟨hJ,(digit_strip_const G j hs' hθ).1 hsW'⟩,by rw [hγEq];exact hγL⟩

/-- The actual backwards lift through k interior states constructs
a genuine finite allowed prefix ending at the given dynamic phase. -/
theorem actual_interior_prefix_ray {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){jA jB:ℤ}
    (hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB):
    ∀k:ℕ,∀z:ℂ,∀θ ∈ Ioo A B,
      (∀i<k,((criticalIter d c)^[n])^[i] z ∈ narrowPuzzle hd c n A B)→
      Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 (((criticalIter d c)^[n])^[k] z))→
      ∃w:List ℤ,w.length=k∧(∀j ∈ w,j ∈ allowedDigits hd c n A B jA jB)∧
        Tendsto (fun t=>physicalStrip hd c (t,wordAngle ((d:ℝ)^n) w θ)) (𝓝[>]0) (𝓝 z):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let D:ℝ:=(d:ℝ)^n
  let S:=allowedDigits hd c n A B jA jB
  have hD:0<D:=by positivity
  have hS:S⊆Icc jA jB:=fun _ h=>h.1
  intro k
  induction k with
  | zero=>
    intro z θ hθ hInterior hLand
    exact ⟨[],rfl,by simp,hLand⟩
  | succ k ih=>
    intro z θ hθ hInterior hLand
    have hInterior':∀i<k,F^[i] (F z) ∈ narrowPuzzle hd c n A B:=by
      intro i hi
      rw [←iterate_succ_apply]
      exact hInterior (i+1) (by omega)
    have hLand':Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 (F^[k] (F z))):=by
      rw [←iterate_succ_apply];exact hLand
    obtain ⟨w,hwlen,hwS,hwLand⟩:=ih (F z) θ hθ hInterior' hLand'
    have hWord:wordAngle D w θ ∈ Ioo A B:=wordAngle_open_interval hD hjA hjB hS w hwS hθ
    obtain ⟨j,hj,hjLand⟩:=actual_selected_predecessor G hjA hjB (hInterior 0 (by omega)) (x:=F z) rfl hWord hwLand
    exact ⟨j::w,by simp [hwlen],fun i hi=>by rcases List.mem_cons.1 hi with h|h;exact h.symm ▸ hj;exact hwS i h,hjLand⟩

lemma angularCore_antitone {D A B:ℝ}{S:Set ℤ}(hD:0<D){jA jB:ℤ}
    (hA:D*A=A+jA)(hB:D*B=B+jB)(hS:S⊆Icc jA jB):
    Antitone (angularCore D A B S):=by
  apply antitone_nat_of_succ_le
  intro k
  induction k with
  | zero=>exact angularCore_subset hD hA hB hS 1
  | succ k ih=>
    intro θ hθ
    change θ ∈ ⋃j:S,(fun v:ℝ=>(v+(j.val:ℝ))/D) '' angularCore D A B S (k+1) at hθ
    obtain ⟨j,v,hv,rfl⟩:=mem_iUnion.1 hθ
    exact mem_iUnion.2 ⟨j,v,ih hv,rfl⟩

/-- Any literal selected finite word followed by the extreme A
endpoint is in the closure of every allowed angular depth. -/
theorem extreme_word_closed_all_depths {D A B:ℝ}{S:Set ℤ}(hD:0<D)(hAB:A<B){jA jB:ℤ}
    (hA:D*A=A+jA)(hB:D*B=B+jB)(hS:S⊆Icc jA jB)(hFirst:jA ∈ S)
    (w:List ℤ)(hw:∀k ∈ w,k ∈ S):
    ∀l:ℕ,wordAngle D w A ∈ closure (angularCore D A B S l):=by
  intro l
  let v:=List.replicate l jA
  let w':=w++v
  have hv:wordAngle D v A=A:=by
    unfold v
    induction l with
    | zero=>rfl
    | succ l ih=>
      rw [List.replicate_succ,wordAngle,ih]
      exact (div_eq_iff hD.ne').2 (by linarith)
  have hw'A:wordAngle D w' A=wordAngle D w A:=by rw [wordAngle_append,hv]
  have hw'S:∀k ∈ w',k ∈ S:=by
    intro k hk
    change k ∈ w++v at hk
    rcases List.mem_append.1 hk with hk|hk
    · exact hw k hk
    · have he:k=jA:=List.eq_of_mem_replicate hk
      rwa [he]
  have hClose:wordAngle D w' A ∈ closure (angularCore D A B S w'.length):=by
    have hInto:wordAngle D w' '' Ioo A B⊆angularCore D A B S w'.length:=by
      rintro _ ⟨t,ht,rfl⟩;exact wordAngle_angularCore w' hw'S ht
    have hcl:A ∈ closure (Ioo A B):=by rw [closure_Ioo hAB.ne];exact ⟨le_rfl,hAB.le⟩
    exact closure_mono hInto (mem_closure_image (wordAngle_continuous w').continuousAt hcl)
  have hLen:l ≤ w'.length:=by simp [w',v]
  rw [←hw'A]
  exact closure_mono (angularCore_antitone hD hA hB hS hLen) hClose

/-- Actual survivor boundary exceptional case: a true parameter
ray landing at c has an angle in the closed allowed angular set
at EVERY finite depth, with no appeal to density inside the
narrow-copy set. -/
theorem actual_boundary_survivor_retained_phase {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){jA jB:ℤ}
    (hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (hRec:∀k:ℕ,((criticalIter d c)^[n])^[k] c ∈ closure (narrowPuzzle hd c n A B))
    (hBoundary:∃k:ℕ,((criticalIter d c)^[n])^[k] c∉narrowPuzzle hd c n A B):
    ∃θ:ℝ,θ ∈ Icc A B∧
      (∀l:ℕ,θ ∈ closure (angularCore ((d:ℝ)^n) A B (allowedDigits hd c n A B jA jB) l))∧
      Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle θ)) (𝓝[>]0) (𝓝 c):=by
  classical
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let D:ℝ:=(d:ℝ)^n
  let S:=allowedDigits hd c n A B jA jB
  let R:=sectorBelow hd c A B 1 q
  let W:=narrowPuzzle hd c n A B
  let k:=Nat.find hBoundary
  let x:=F^[k] c
  have hD:0<D:=by positivity
  have hS:S⊆Icc jA jB:=fun _ h=>h.1
  have hBefore:∀j<k,F^[j] c ∈ W:=by
    intro j hj
    by_contra h
    exact (not_le_of_gt hj) (Nat.find_min' hBoundary h)
  have hxOut:x∉W:=Nat.find_spec hBoundary
  have hxC:x ∈ closure W:=hRec k
  have hcK:c ∈ filledJuliaSet d c:=by
    have h0:(0:ℂ) ∈ filledJuliaSet d c:=G.hc
    have h:(0:ℂ) ∈ (criticalIter d c)⁻¹' filledJuliaSet d c:=(preimage_filledJuliaSet hd (c:=c)).symm ▸ h0
    simpa [criticalIter,zero_pow (by omega:d ≠ 0)] using h
  have hxK:x ∈ filledJuliaSet d c:=by
    have hf:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
      intro z hz;change z ∈ (criticalIter d c)⁻¹' filledJuliaSet d c;rwa [preimage_filledJuliaSet hd]
    exact ((hf.iterate n).iterate k) hcK
  obtain ⟨hxF,_⟩:=actual_narrow_nonopen_filled_boundary G hxC hxK hxOut
  have hxR:x ∈ R:=by
    by_cases hk:k=0
    · simpa [x,hk] using G.criticalR
    · have hPrev:F^[k-1] c ∈ W:=hBefore (k-1) (by omega)
      rw [show W=narrowPuzzle hd c n A B from rfl,Gate.narrowPuzzle_eq G] at hPrev
      have hNext:F (F^[k-1] c) ∈ R:=hPrev.2
      rw [←iterate_succ_apply' F (k-1) c,show (k-1).succ=k by omega] at hNext
      exact hNext
  have hxne:x ≠ q:=by
    intro he
    rw [he] at hxR
    exact connectedComponentIn_subset _ _ hxR.1 (Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩)
  obtain ⟨j,hj,hArm⟩:=actual_narrow_boundary_selected_Aarm G hjA hjB hxC hxK hxOut
  let a:ℝ:=(A+(j:ℝ))/D
  have haA:A ≤ a:=by
    apply (le_div_iff₀ hD).2
    change A*D ≤ A+(j:ℝ)
    change D*A=A+jA at hjA
    have h:(jA:ℝ) ≤ j:=by exact_mod_cast hj.1.1
    linarith
  have haB:a<B:=by
    apply (div_lt_iff₀ hD).2
    change A+(j:ℝ)<B*D
    change D*B=B+jB at hjB
    have h:(j:ℝ) ≤ jB:=by exact_mod_cast hj.1.2
    linarith [G.hAB]
  have haAI:A<a:=by
    apply lt_of_le_of_ne haA
    intro he
    have hA':Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 x):=by rw [he];exact hArm
    exact hxne (tendsto_nhds_unique hA' G.landingA)
  obtain ⟨w,hwLen,hwS,hwLand⟩:=actual_interior_prefix_ray G hjA hjB k c a ⟨haAI,haB⟩ hBefore hArm
  let v:=w++[j]
  let θ:=wordAngle D v A
  have hθEq:θ=wordAngle D w a:=by
    dsimp [θ,v]
    rw [wordAngle_append]
    rfl
  have hθL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 c):=by rw [hθEq];exact hwLand
  have hθAB:θ ∈ Ioo A B:=by rw [hθEq];exact wordAngle_open_interval hD hjA hjB hS w hwS ⟨haAI,haB⟩
  have hvS:∀i ∈ v,i ∈ S:=by
    intro i hi
    change i ∈ w++[j] at hi
    rcases List.mem_append.1 hi with hi|hi
    · exact hwS i hi
    · have h:i=j:=by simpa using hi
      rwa [h]
  have hPhaseEq:∃J:ℤ,(d:ℝ)^(n*v.length)*θ=A+J:=actual_word_integer_lift hd (n:=n) v A
  obtain ⟨J,hJ⟩:=hPhaseEq
  have hPhase:(phaseAngle θ)^(d^(n*v.length))=phaseAngle A:=by
    rw [←phaseAngle_pow]
    exact (phaseAngle_eq_iff).2 ⟨J,by exact_mod_cast hJ⟩
  have hPcf:∃u v:ℕ,u<v∧orbitPoint d c c u=orbitPoint d c c v:=by
    refine ⟨n*(k+1),n*(k+2),Nat.mul_lt_mul_of_pos_left (by omega) G.hn,?_⟩
    have he:F^[k+1] c=q:=by rw [iterate_succ_apply' F k c];exact hxF
    have he':F^[k+2] c=q:=by rw [iterate_succ_apply' F (k+1) c,he];exact G.hFix
    simpa only [orbitPoint,iterate_mul] using he.trans he'.symm
  have hPhasePer:(((phaseAngle θ)^(d^(n*v.length)))^(d^n))=(phaseAngle θ)^(d^(n*v.length)):=by rw [hPhase,G.hAP]
  have hParam:= (postcritical_phase_correspondence hd G.hn G.hc (norm_phaseAngle θ) hPhasePer hPcf).2
    (show Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>]0) (𝓝 c) from by simpa only [physicalStrip_eq_angle_ray] using hθL)
  obtain ⟨_,hFirst,_⟩:=actual_extreme_digits_selected G hjA hjB
  exact ⟨θ,⟨hθAB.1.le,hθAB.2.le⟩,extreme_word_closed_all_depths hD G.hAB hjA hjB hS hFirst v hvS,hParam⟩

end GeneralMultibrot.ActualNarrowRetainedBoundaryPhase
end PartActualNarrowRetainedBoundaryPhase

section PartActualNarrowFiniteSurvival
/- Finite survivor itineraries at actual nonexceptional parameters
are compared to a single true exterior parameter phase via the
moving finite ray graph. Exact low Green heights convert this to
the actual allowed affine angular core, with no abstract tuning. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowFixedStrips
open GeneralMultibrot.ActualNarrowAllowedDigits GeneralMultibrot.ActualNarrowIteratedCore
open GeneralMultibrot.ActualNarrowAngularIteration GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowPuzzlePhaseTransport GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualNarrowHighSampleTransport GeneralMultibrot.ActualFiniteCutExteriorHorizon
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.PeriodicLandingMonodromy GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualStrictEventualParameter GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualNarrowFiniteSurvival
set_option maxHeartbeats 2600000

/-- Every actual completed parameter ray of a finite eventual phase
lies in the genuine finite forbidden set. -/
theorem actual_cut_ray_in_eventualForbidden {d m n:ℕ}(hd:2 ≤ d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c){θ:ℝ}{r:ℂ}
    (hθ:phaseAngle θ ∈ eventualPhaseSet d m n)
    (hL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle θ)) (𝓝[>]0) (𝓝 r)):
    actualClosedParameterRay E θ r⊆eventualForbidden d hd m n:=by
  rw [completed_parameterRay_eq hd E,strip_zero_phaseAngle]
  intro z hz
  apply Or.inr
  refine mem_iUnion.2 ⟨⟨phaseAngle θ,hθ⟩,?_⟩
  rw [phaseParameters_eq_ray hd E hE (norm_phaseAngle θ)]
  rcases hz with hz|⟨s,hs,rfl⟩
  · rw [hz]
    apply mem_closure_of_tendsto hL
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mem_image_of_mem _ ht
  · exact subset_closure (mem_image_of_mem _ hs)

/-- If a genuine exterior parameter sample is in the same
actual open wake, its phase has its literal representative in
that angular interval. -/
theorem actual_exterior_phase_inside_wake {d:ℕ}(hd:2 ≤ d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c){A B:ℝ}{r b v:ℂ}
    (hAB:A<B)(hB1:B<A+1)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (hv:‖v‖=1)(hb:b ∈ phaseParameters d (fun p=>globalPhi d hd p.1 p.2) v)
    (hbW:b ∈ Wake E A B r (parameterStrip E (1,(A+B)/2))):
    ∃θ ∈ Ioo A B,phaseAngle θ=v:=by
  obtain ⟨a,ha⟩:=exists_real_angle hv
  obtain ⟨j,hjA,hj1⟩:=normalize_angle_interval A a
  let θ:=a+j
  have hθ:phaseAngle θ=v:=((phaseAngle_eq_iff).2 ⟨j,rfl⟩).trans ha
  rw [phaseParameters_eq_ray hd E hE hv] at hb
  obtain ⟨s,hs,hb⟩:=hb
  have hsD:0<(d:ℝ)*s:=mul_pos (by exact_mod_cast (show 0<d by omega)) (show 0<s from hs)
  have hStrip:parameterStrip E ((d:ℝ)*s,θ)=b:=by
    rw [parameterStrip_as_ray hd E,strip_zero_phaseAngle,hθ]
    simpa [show (d:ℝ)*s/(d:ℝ)=s by field_simp] using hb
  have hLineA:=ActualStrictEventualParameter.parameterStrip_lands_of_phase hd E hA
  have hLineB:=ActualStrictEventualParameter.parameterStrip_lands_of_phase hd E hB
  obtain ⟨_,_,hDis,_,_,hRight⟩:=parameter_ray_pair_two_components hd E hAB hB1 hLineA hLineB
  have hθA:A<θ:=by
    apply lt_of_le_of_ne hjA
    intro he
    have hbG:b ∈ actualClosedParameterRay E A r:=⟨_,hsD.le,by rw [he];simpa [completedParameterRay,extendLanding,hsD] using hStrip⟩
    exact connectedComponentIn_subset _ _ hbW (Or.inl hbG)
  have hθB:θ<B:=by
    by_contra! h
    rcases h.lt_or_eq with hbθ|he
    · exact disjoint_left.1 hDis hbW (hRight ⟨((d:ℝ)*s,θ),⟨hsD,⟨hbθ,hj1⟩⟩,hStrip⟩)
    · have hbG:b ∈ actualClosedParameterRay E B r:=⟨_,hsD.le,by rw [he];simpa [completedParameterRay,extendLanding,hsD] using hStrip⟩
      exact connectedComponentIn_subset _ _ hbW (Or.inr hbG)
  exact ⟨θ,⟨hθA,hθB⟩,hθ⟩

/-- Low actual ray heights of the same non-marked phase belong to
the same narrow puzzle component. The entire vertical segment
lies in the true truncated physical slit complement. -/
theorem actual_low_phase_height_same {d n:ℕ}(hd:2 ≤ d){c:ℂ}(hc:c ∈ multibrotSet d)
    {A B:ℝ}{u:ℂ}(hu:‖u‖=1)(hOff:u∉narrowPhases d n A B)
    {s t:ℝ}(hs:s ∈ Ioo 0 (1/(d:ℝ)^n))(ht:t ∈ Ioo 0 (1/(d:ℝ)^n)):
    DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u s ∈ narrowPuzzle hd c n A B↔
      DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u t ∈ narrowPuzzle hd c n A B:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let C:=puzzleRegion hd c (narrowPhases d n A B) (1/(d:ℝ)^n)
  let L:=DynamicalRays.rayPt χ c u '' Ioo 0 (1/(d:ℝ)^n)
  have hLC:IsPreconnected L:=
    isPreconnected_Ioo.image _ ((continuousOn_ray hd (globalChart d hd) hc hu).mono fun _ h=>h.1)
  have hSub:L⊆C:=by
    rintro _ ⟨r,hr,rfl⟩
    refine ⟨by change greenPotential d c (DynamicalRays.rayPt χ c u r)<1/(d:ℝ)^n;rw [ray_green hd (globalChart d hd) hc hu hr.1];exact hr.2,?_⟩
    rintro ⟨v,hv,h⟩
    rcases h with ⟨t,ht,he⟩|hLand
    · have hφ:=congrArg (actualExternalPhase hd c) he
      rw [actualExternalPhase_ray hd hc hv.1 ht,actualExternalPhase_ray hd hc hu hr.1] at hφ
      exact hOff (hφ ▸ hv)
    · have hFr:=landing_mem_boundary hd (globalChart d hd) hc hv.1 hLand
      have hK:=frontier_subset_closure hFr
      rw [(isClosed_filledJuliaSet hd c).closure_eq] at hK
      exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu hr.1 hK
  let a:=narrowSample hd c n A B
  have hsL:DynamicalRays.rayPt χ c u s ∈ L:=mem_image_of_mem _ hs
  have htL:DynamicalRays.rayPt χ c u t ∈ L:=mem_image_of_mem _ ht
  change DynamicalRays.rayPt χ c u s ∈ connectedComponentIn C a↔DynamicalRays.rayPt χ c u t ∈ connectedComponentIn C a
  constructor
  · intro h;rw [connectedComponentIn_eq h];exact hLC.subset_connectedComponentIn hsL hSub htL
  · intro h;rw [connectedComponentIn_eq h];exact hLC.subset_connectedComponentIn htL hSub hsL

/-- Actual iterated core membership iff all the first h return
states lie in the genuine one-step narrow puzzle. -/
theorem actual_iterated_core_finite_survival {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){h:ℕ}(hh:0<h){z:ℂ}:
    z ∈ iteratedCore ((criticalIter d c)^[n]) (backwardSource d c n 0 V q) (sectorBelow hd c A B 1 q) h↔
      ∀k<h,((criticalIter d c)^[n])^[k] z ∈ narrowPuzzle hd c n A B:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let U:=backwardSource d c n 0 V q
  let R:=sectorBelow hd c A B 1 q
  let W:=narrowPuzzle hd c n A B
  have hW:W=U∩F⁻¹' R:=Gate.narrowPuzzle_eq G
  have hSide:=Gate.iteratedCore_sector G
  have hAux:∀h:ℕ,∀z:ℂ,z ∈ iteratedCore F U R h↔(∀k<h,F^[k] z ∈ W)∧F^[h] z ∈ R:=by
    intro h
    induction h with
    | zero=>intro z;simp [iteratedCore]
    | succ h ih=>
      intro z
      constructor
      · intro hz
        have hTail:=ih (F z) |>.1 hz.2
        refine ⟨?_,by simpa only [iterate_succ_apply] using hTail.2⟩
        intro k hk
        cases k with
        | zero=>rw [iterate_zero,id_eq,hW];exact ⟨hz.1,hSide h hz.2⟩
        | succ k=>rw [iterate_succ_apply];exact hTail.1 k (by omega)
      · intro hz
        have hz0:=hz.1 0 (by omega)
        rw [iterate_zero,id_eq,hW] at hz0
        refine ⟨hz0.1,(ih (F z)).2 ⟨?_,?_⟩⟩
        · intro k hk
          rw [←iterate_succ_apply];exact hz.1 (k+1) (by omega)
        · rw [←iterate_succ_apply];exact hz.2
  rw [hAux]
  constructor
  · exact fun h=>h.1
  · intro hAll
    refine ⟨hAll,?_⟩
    have hLast:=hAll (h-1) (by omega)
    change F^[h-1] z ∈ W at hLast
    rw [hW] at hLast
    have he:F (F^[h-1] z) ∈ R:=hLast.2
    rw [←iterate_succ_apply' F (h-1) z,show (h-1).succ=h by omega] at he
    exact he


/-- A single genuine exterior phase in the same finite forbidden
component controls every finite narrow return state and the exact
allowed angular core. -/
theorem actual_generic_finite_survival_angle {d n:ℕ}{hd:2 ≤ d}{c q r:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V)
    (hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hRA:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hRB:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (hWake:c ∈ Wake (canonicalExteriorData d hd) A B r (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2)))
    {jA jB:ℤ}(hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (h:ℕ)(hh:0<h)
    (hOff:c∉eventualForbidden d hd (n*h+1+n+n) n):
    ∃ b:ℂ,∃θ ∈ Ioo A B,
      b ∈ connectedComponentIn (eventualForbidden d hd (n*h+1+n+n) n)ᶜ c∧
      b ∈ phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (phaseAngle θ)∧
      ((∀k<h,((criticalIter d c)^[n])^[k] c ∈ narrowPuzzle hd c n A B)↔
      θ ∈ angularCore ((d:ℝ)^n) A B (allowedDigits hd c n A B jA jB) h) := by
  classical
  let E:=canonicalExteriorData d hd
  let D:ℝ:=(d:ℝ)^n
  let J:=n*h+1
  let Gcut:=eventualForbidden d hd (J+n+n) n
  let PS:=narrowPhases d n A B
  have hP:PS.Finite:=pulledPhases_finite hd ((finite_singleton (phaseAngle B)).insert (phaseAngle A))
  letI:Fintype PS:=hP.fintype
  let k:=Fintype.card PS
  let e:PS≃Fin k:=Fintype.equivFin PS
  let u:Fin k→ℂ:=fun i=>e.symm i
  have hRange:range u=PS:=by
    ext v
    constructor
    · rintro ⟨i,rfl⟩;exact (e.symm i).2
    · intro hv;exact ⟨e ⟨v,hv⟩,by simp [u]⟩
  have hQ:({phaseAngle A,phaseAngle B}:Set ℂ)⊆eventualPhaseSet d 0 n:=by
    intro v hv
    rcases mem_insert_iff.1 hv with rfl|hv
    · exact ⟨norm_phaseAngle _,by simpa using G.hAP⟩
    · rw [mem_singleton_iff.1 hv];exact ⟨norm_phaseAngle _,by simpa using hBP⟩
  have hU(i:Fin k):u i ∈ eventualPhaseSet d n n:=pulledPhases_eventual hQ (e.symm i).2
  have hInj:Injective u:=Subtype.val_injective.comp e.symm.injective
  have hLa(i:Fin k):∃w:ℂ,Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>]0) (𝓝 w):=by
    obtain ⟨Y,_,_,hYL⟩:=exists_actual_eventual_landing_motion hd G.hn (hU i)
    let cc:motionDomain d hd n n:=⟨c,fun hc=>hOff (actual_eventualForbidden_mono hd (by omega:n ≤ J+n+n) hc)⟩
    exact ⟨Y cc,hYL cc G.hc⟩
  let s:=phaseAngle (narrowAngle d n A B)
  have hSNe:∀ i:Fin k,s ≠ u i:=by
    intro i he
    apply actual_narrow_sample_off_pulled_phases hd G.hAB G.hB1 G.hAP
    change s ∈ PS
    rw [he];exact (e.symm i).2
  obtain ⟨b,v,hbG,hv,hbPhase,hIt⟩:=actual_exterior_sample_for_critical_horizon (J:=J) hd G.hn hU hInj G.hc hOff
  have hOldA:phaseAngle A ∈ eventualPhaseSet d (J+n+n) n:=eventualPhaseSet_of_early_periodicity (j:=0) (by omega) (norm_phaseAngle _) (by simpa using G.hAP)
  have hOldB:phaseAngle B ∈ eventualPhaseSet d (J+n+n) n:=eventualPhaseSet_of_early_periodicity (j:=0) (by omega) (norm_phaseAngle _) (by simpa using hBP)
  have hCut:Cut E A B r⊆Gcut:=union_subset
    (actual_cut_ray_in_eventualForbidden hd E (canonicalExteriorData_eq d hd) hOldA hRA)
    (actual_cut_ray_in_eventualForbidden hd E (canonicalExteriorData_eq d hd) hOldB hRB)
  have hbW:b ∈ Wake E A B r (parameterStrip E (1,(A+B)/2)):=by
    have hb':b ∈ connectedComponentIn (Cut E A B r)ᶜ c:=connectedComponentIn_mono _ (compl_subset_compl.2 hCut) hbG
    have he:Wake E A B r (parameterStrip E (1,(A+B)/2))=connectedComponentIn (Cut E A B r)ᶜ c:=connectedComponentIn_eq hWake
    exact he.symm ▸ hb'
  obtain ⟨θ,hθ,hθv⟩:=actual_exterior_phase_inside_wake hd E (canonicalExteriorData_eq d hd) G.hAB G.hB1 hRA hRB hv hbPhase hbW
  refine ⟨b,θ,hθ,hbG,hθv.symm ▸ hbPhase,?_⟩
  let z:=physicalStrip hd c (1/(2*D^h),θ)
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let W:=narrowPuzzle hd c n A B
  have hD:0<D:=by dsimp [D];positivity
  have hD1:1 ≤ D:=one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hDp:0<D^h:=pow_pos hD h
  have hs:1/(2*D^h) ∈ Ioo 0 (1/D^h):=⟨by positivity,by rw [div_lt_div_iff₀ (by positivity) (by positivity)];nlinarith only [hDp]⟩
  have hPt(l:ℕ)(hl:l<h): F^[l] c ∈ W↔F^[l] z ∈ W:=by
    let j:=n*l+1
    have hj:0<j:=by omega
    have hjJ:j ≤ J:=by dsimp [j,J];nlinarith
    have hIt':=(hIt j hj hjJ s (norm_phaseAngle _) hSNe)
    have hpEq:criticalOrbit d c j=F^[l] c:=by
      change (criticalIter d c)^[n*l+1] 0=_
      rw [iterate_succ_apply,PolynomialCovering.criticalIter_zero (by omega:0<d),iterate_mul]
    have hNormV:‖v^(d^(j-1))‖=1:=by simp [norm_pow,hv]
    have hCritK:=criticalOrbit_in_filled_of_connected hd G.hc j
    have hC:criticalOrbit d c j ∈ W↔DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c (v^(d^(j-1))) ((1/D)/2) ∈ W:=
      (actual_narrow_piece_iff_canonical hd G.hc G.hAB G.hB1 G.hAP u hRange hLa hCritK).trans
        (hIt'.2.trans (actual_high_sample_iff_narrow_sample hd G.hc G.hAB G.hB1 G.hAP u hRange hLa hNormV hIt'.1))
    have hOff':v^(d^(j-1))∉PS:=by intro hv;rw [←hRange] at hv;obtain ⟨i,hi⟩:=hv;exact hIt'.1 i hi.symm
    let t:=D^l*(1/(2*D^h))
    have hPow:D^(l+1) ≤ D^h:=pow_le_pow_right₀ hD1 (by omega)
    have hHeight:t ∈ Ioo 0 (1/D):=by
      refine ⟨by dsimp [t];positivity,?_⟩
      apply (lt_div_iff₀ hD).2
      have hEq:t*D=D^(l+1)/(2*D^h):=by dsimp [t];rw [pow_succ];ring
      rw [hEq]
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [pow_pos hD h])
    have hMid:(1/D)/2 ∈ Ioo 0 (1/D):=⟨by positivity,half_lt_self (by positivity)⟩
    have hVert:=actual_low_phase_height_same hd G.hc hNormV hOff' hMid hHeight
    have hEqPhase:phaseAngle (D^l*θ)=v^(d^(j-1)):=by
      rw [show D^l=(d^(n*l):ℕ) by simp [D,pow_mul],phaseAngle_pow,hθv,show j-1=n*l by simp [j]]
    have hMap:F^[l] z=DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c (v^(d^(j-1))) t:=by
      change ((criticalIter d c)^[n])^[l] (physicalStrip hd c (1/(2*D^h),θ))=_
      rw [←iterate_mul,physicalStrip_iterate hd G.hc hs.1 (n*l)]
      change physicalStrip hd c ((d:ℝ)^(n*l)*(1/(2*D^h)),(d:ℝ)^(n*l)*θ)=_
      rw [pow_mul,show (d:ℝ)^n=D from rfl,physicalStrip_eq_angle_ray,hEqPhase]
    rw [←hpEq,hMap]
    exact hC.trans hVert
  have hAll:(∀l<h,F^[l] c ∈ W)↔∀l<h,F^[l] z ∈ W:=
    ⟨fun h l hl=>(hPt l hl).1 (h l hl),fun h l hl=>(hPt l hl).2 (h l hl)⟩
  exact hAll.trans ((actual_iterated_core_finite_survival G hh).symm.trans (actual_iterated_angular_core G hjA hjB h hs hθ))

end GeneralMultibrot.ActualNarrowFiniteSurvival
end PartActualNarrowFiniteSurvival

section PartActualNarrowFamilyPersistence
/- Relative open/closed finite survivor tests from the already
verified moving actual narrow graph lemmas. A true repelling Gate
can be chosen separately at each parameter; continuity of a
symbolically supplied family is not assumed. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowSourceClosedGraph
open GeneralMultibrot.ActualNarrowSourceOpenPersistence GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCharacteristicSectorCore
namespace GeneralMultibrot.ActualNarrowFamilyPersistence
set_option maxHeartbeats 1500000

/-- Every finite closed recurrence condition is closed relative
to the actual open old wake, and every finite interior recurrence
condition is open there. -/
theorem actual_gate_family_open_closed {d n:ℕ}(hd:2 ≤ d)(hn:0<n){T:Set ℂ}(hT:T⊆multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→n ≤ j)
    (hGate:∀c:T,∃q:ℂ,∃P V:Set ℂ,Gate (n:=n) hd (c:ℂ) q A B 1 P V∧1<‖cycleMultiplier d c q n‖)
    (k:ℕ):
    IsClosed {c:T|criticalOrbit d c (n*k+1) ∈ closure (narrowPuzzle hd c n A B)}∧
    IsOpen {c:T|criticalOrbit d c (n*k+1) ∈ narrowPuzzle hd c n A B}:=by
  classical
  choose Y P V hData using hGate
  have hY(c:T):PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖:=
    ⟨⟨hn,(hData c).1.hFix⟩,(hData c).2⟩
  have hA:∀c:T,A ∈ landingAngles d hd c (Y c):=fun c=>(hData c).1.hA
  have hB:∀c:T,B ∈ landingAngles d hd c (Y c):=fun c=>(hData c).1.hB
  let Z:T→ℂ:=fun c=>criticalOrbit d c (n*k+1)
  have hZ:Continuous Z:=(continuous_criticalOrbit d _).comp continuous_subtype_val
  let C:Set T:={c|Z c ∈ closure (narrowPuzzle hd c n A B)}
  let O:Set T:={c|Z c ∈ narrowPuzzle hd c n A B}
  refine ⟨?_,?_⟩
  · change IsClosed C
    apply isClosed_of_closure_subset
    intro c hc
    let l:=𝓝[C] c
    haveI:NeBot l:=mem_closure_iff_nhdsWithin_neBot.1 hc
    have hMem:∀ᶠ c':T in l,Z c' ∈ closure (narrowPuzzle hd c' n A B):=self_mem_nhdsWithin
    exact actual_narrow_source_closed_graph hd hn hT hAB hB1 hAP hBP hAM hY hA hB c
      (hData c).1.hcU (hData c).1.hEx (hData c).1.hAvoid
      nhdsWithin_le_nhds (hZ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hMem
  · change IsOpen O
    apply isOpen_iff_mem_nhds.2
    intro c hc
    exact actual_narrow_source_open_persistence hd hn hT hAB hB1 hAP hBP hY hA hB c hc le_rfl hZ.continuousAt.tendsto

/-- Failure of a finite closed recurrence at an actual open-wake
point persists on an ambient open neighborhood relative to the
wake. -/
theorem actual_gate_family_local_failure {d n:ℕ}(hd:2 ≤ d)(hn:0<n){T:Set ℂ}(hT:T⊆multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→n ≤ j)
    (hGate:∀c:T,∃q:ℂ,∃P V:Set ℂ,Gate (n:=n) hd (c:ℂ) q A B 1 P V∧1<‖cycleMultiplier d c q n‖)
    (k:ℕ){x:ℂ}(hx:x ∈ T)(hxFail:criticalOrbit d x (n*k+1)∉closure (narrowPuzzle hd x n A B)):
    ∃O:Set ℂ,IsOpen O∧x ∈ O∧∀y ∈ T∩O,criticalOrbit d y (n*k+1)∉closure (narrowPuzzle hd y n A B):=by
  let H:={c:T|criticalOrbit d c (n*k+1) ∈ closure (narrowPuzzle hd c n A B)}
  have hH:IsClosed H:=(actual_gate_family_open_closed hd hn hT hAB hB1 hAP hBP hAM hGate k).1
  obtain ⟨O,hO,hEq⟩:=isOpen_induced_iff.1 hH.isOpen_compl
  have hxH:(⟨x,hx⟩:T) ∈ Hᶜ:=hxFail
  refine ⟨O,hO,?_,?_⟩
  · have h:(⟨x,hx⟩:T) ∈ Subtype.val ⁻¹' O:=hEq.symm ▸ hxH
    exact h
  · intro y hy
    have he:(⟨y,hy.1⟩:T) ∈ Subtype.val ⁻¹' O:=hy.2
    have h:(⟨y,hy.1⟩:T) ∈ Hᶜ:=hEq ▸ he
    exact h

/-- Finite interior survivor states persist simultaneously on an
ambient open neighborhood relative to the old wake. -/
theorem actual_gate_family_local_survival {d n:ℕ}(hd:2 ≤ d)(hn:0<n){T:Set ℂ}(hT:T⊆multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→n ≤ j)
    (hGate:∀c:T,∃q:ℂ,∃P V:Set ℂ,Gate (n:=n) hd (c:ℂ) q A B 1 P V∧1<‖cycleMultiplier d c q n‖)
    (l:ℕ){x:ℂ}(hx:x ∈ T)(hxGood:∀k<l,criticalOrbit d x (n*k+1) ∈ narrowPuzzle hd x n A B):
    ∃O:Set ℂ,IsOpen O∧x ∈ O∧∀y ∈ T∩O,∀k<l,criticalOrbit d y (n*k+1) ∈ narrowPuzzle hd y n A B:=by
  classical
  let O:Set T:=⋂k:Fin l,{c:T|criticalOrbit d c (n*k.val+1) ∈ narrowPuzzle hd c n A B}
  have hO:IsOpen O:=isOpen_iInter_of_finite fun k=>(actual_gate_family_open_closed hd hn hT hAB hB1 hAP hBP hAM hGate k.val).2
  obtain ⟨U,hU,hEq⟩:=isOpen_induced_iff.1 hO
  have hxO:(⟨x,hx⟩:T) ∈ O:=mem_iInter.2 fun k=>hxGood k.val k.isLt
  refine ⟨U,hU,?_,?_⟩
  · have h:(⟨x,hx⟩:T) ∈ Subtype.val ⁻¹' U:=hEq.symm ▸ hxO
    exact h
  · intro y hy k hk
    have he:(⟨y,hy.1⟩:T) ∈ Subtype.val ⁻¹' U:=hy.2
    have h:(⟨y,hy.1⟩:T) ∈ O:=hEq ▸ he
    exact mem_iInter.1 h ⟨k,hk⟩

end GeneralMultibrot.ActualNarrowFamilyPersistence
end PartActualNarrowFamilyPersistence

section PartActualNarrowGapCutSystem
/- All new physical parameter gaps up to a finite horizon form a
finite family of true ray-pair wakes, with every boundary point in
the actual narrow-copy survivor locus. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowWordGap GeneralMultibrot.ActualNarrowWordPreperiod
open GeneralMultibrot.ActualNarrowAllowedDigits GeneralMultibrot.ActualNarrowGateCore
open GeneralMultibrot.ActualNarrowParameterGap GeneralMultibrot.ActualNarrowFiniteSurvival
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualStrictEventualParameter
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualParameterSectorSeparation
namespace GeneralMultibrot.ActualNarrowGapCutSystem
set_option maxHeartbeats 2200000

def newGapPairs (D A B:ℝ)(S:Set ℤ)(h:ℕ):Set (ℝ × ℝ):=
  {p|∃(w:List ℤ)(i j:ℤ),w.length+1 ≤ h∧(∀k ∈ w,k ∈ S)∧i ∈ S∧j ∈ S∧i<j∧
    (∀k ∈ S,¬(i<k∧k<j))∧p=(wordAngle D (w++[i]) B,wordAngle D (w++[j]) A)}

lemma newGap_pair_bounds {D A B:ℝ}{S:Set ℤ}{h:ℕ}(hD:0<D)(hAB:A<B)(hB1:B<A+1)
    {jA jB:ℤ}(hA:D*A=A+jA)(hB:D*B=B+jB)(hS:S⊆Icc jA jB)
    {p:ℝ × ℝ}(hp:p ∈ newGapPairs D A B S h):
    A<p.1∧p.1<p.2∧p.2<B:=by
  obtain ⟨w,i,j,_,hw,hi,hj,hij,_,rfl⟩:=hp
  have hBnd:=sibling_bounds hD hAB hB1 hA hB hS hi hj hij
  rw [wordAngle_append,wordAngle_append]
  have hα:=wordAngle_open_interval hD hA hB hS w hw
    (show wordAngle D [i] B ∈ Ioo A B from ⟨hBnd.1,hBnd.2.1.trans hBnd.2.2⟩)
  have hβ:=wordAngle_open_interval hD hA hB hS w hw
    (show wordAngle D [j] A ∈ Ioo A B from ⟨hBnd.1.trans hBnd.2.1,hBnd.2.2⟩)
  exact ⟨hα.1,wordAngle_increasing hD w hBnd.2.1,hβ.2⟩

/-- Finiteness of actual new gap pairs at a given horizon follows
from finite eventually periodic phases and the unique real angular
representatives, not an abstract finite word counting premise. -/
theorem actual_new_gap_pairs_finite {d n:ℕ}(hd:2 ≤ d)(hn:0<n){A B:ℝ}
    (hAB:A<B)(hB1:B<A+1)(hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    {S:Set ℤ}{jA jB:ℤ}(hA:(d:ℝ)^n*A=A+jA)(hB:(d:ℝ)^n*B=B+jB)(hS:S⊆Icc jA jB)
    (h:ℕ):(newGapPairs ((d:ℝ)^n) A B S h).Finite:=by
  let D:ℝ:=(d:ℝ)^n
  have hFin:S.Finite:=(Set.finite_Icc jA jB).subset hS
  let T: Set (List ℤ × ℤ × ℤ) :=
    {p | p.1.length+1 ≤ h ∧ (∀k ∈ p.1,k ∈ S) ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S}
  have hT:T.Finite:=ActualFiniteSelectedWords.finite_gap_indices hFin h
  let f:List ℤ × ℤ × ℤ → ℝ × ℝ:=fun t=>
    (wordAngle D (t.1++[t.2.1]) B,wordAngle D (t.1++[t.2.2]) A)
  apply (hT.image f).subset
  intro p hp
  obtain ⟨w,i,j,hw,hWS,hi,hj,_,_,he⟩:=hp
  exact ⟨(w,i,j),⟨hw,hWS,hi,hj⟩,he.symm⟩

/-- The physical open wake associated to a genuine ray pair has
frontier contained in that exact completed parameter cut. -/
theorem actual_gap_wake_frontier_subset {d:ℕ}(hd:2 ≤ d)(E:ExteriorData d)
    {α β:ℝ}{r:ℂ}(hAB:α<β)(hB1:β<α+1)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r)):
    frontier (Wake E α β r (parameterStrip E (1,(α+β)/2)))⊆Cut E α β r:=by
  let C:=Cut E α β r
  let U:=Wake E α β r (parameterStrip E (1,(α+β)/2))
  let W:=Wake E α β r (parameterStrip E (1,(β+α+1)/2))
  obtain ⟨hU,hW,hDis,hAll,_,_⟩:=parameter_ray_pair_two_components hd E hAB hB1
    (parameterStrip_lands_of_phase hd E hA) (parameterStrip_lands_of_phase hd E hB)
  have hAll':U∪W=Cᶜ:=hAll
  intro x hx
  by_contra hxCut
  have hxSide:x ∈ U∪W:=by rw [hAll'];exact hxCut
  rcases hxSide with h|h
  · exact hx.2 (hU.interior_eq.symm ▸ h)
  · exact disjoint_left.1 (hDis.closure_left hW) hx.1 h

/-- The closed retained side is the complement of the actual open
gap wake. -/
theorem actual_gap_retained_side_complement {d:ℕ}(hd:2 ≤ d)(E:ExteriorData d)
    {α β:ℝ}{r:ℂ}(hAB:α<β)(hB1:β<α+1)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r)):
    CutTopology.side (Cut E α β r) (parameterStrip E (1,(β+α+1)/2)) =
      (Wake E α β r (parameterStrip E (1,(α+β)/2)))ᶜ:=by
  let C:=Cut E α β r
  let U:=Wake E α β r (parameterStrip E (1,(α+β)/2))
  let W:=Wake E α β r (parameterStrip E (1,(β+α+1)/2))
  obtain ⟨_,_,hDis,hAll,_,_⟩:=parameter_ray_pair_two_components hd E hAB hB1
    (parameterStrip_lands_of_phase hd E hA) (parameterStrip_lands_of_phase hd E hB)
  have hAll':U∪W=Cᶜ:=hAll
  change W∪C=Uᶜ
  ext x
  constructor
  · rintro (h|h) hx
    · exact disjoint_left.1 hDis hx h
    · exact connectedComponentIn_subset _ _ hx h
  · intro hx
    by_cases hc:x ∈ C
    · exact Or.inr hc
    · have he:x ∈ U∪W:=by rw [hAll'];exact hc
      exact Or.inl (he.resolve_left hx)

end GeneralMultibrot.ActualNarrowGapCutSystem
end PartActualNarrowGapCutSystem

section PartActualNarrowGenericGapPositions
/- Genuine generic finite horizon positions relative to every
actual omitted-word parameter gap. One exterior parameter phase
determines both the critical survival and the strict gap side. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGapCutSystem GeneralMultibrot.ActualNarrowFiniteSurvival
open GeneralMultibrot.ActualNarrowAllowedDigits GeneralMultibrot.ActualNarrowGateCore
open GeneralMultibrot.ActualNarrowWordGap GeneralMultibrot.ActualNarrowWordPreperiod
open GeneralMultibrot.ActualNarrowAngularIteration GeneralMultibrot.ActualNarrowRetainedBoundaryPhase
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualStrictEventualParameter
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.PeriodicLandingMonodromy GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualNarrowPuzzleRegion
namespace GeneralMultibrot.ActualNarrowGenericGapPositions
set_option maxHeartbeats 2500000

/-- At fixed depth, every true affine word endpoint has eventual
phase bounded by n times that depth, even when it is not a new
internal gap endpoint. -/
theorem actual_word_endpoint_eventual {d n h:ℕ}(hd:2 ≤ d){A:ℝ}
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(w:List ℤ)(hw:w.length ≤ h):
    phaseAngle (wordAngle ((d:ℝ)^n) w A) ∈ eventualPhaseSet d (n*h) n:=by
  obtain ⟨J,hJ⟩:=actual_word_integer_lift hd (n:=n) w A
  have hPow:(phaseAngle (wordAngle ((d:ℝ)^n) w A))^(d^(n*w.length))=phaseAngle A:=by
    rw [←phaseAngle_pow]
    exact (phaseAngle_eq_iff).2 ⟨J,by exact_mod_cast hJ⟩
  exact eventualPhaseSet_of_early_periodicity (Nat.mul_le_mul_left n hw) (norm_phaseAngle _) (by rw [hPow,hAP])

lemma actual_gap_pair_phases_eventual {d n h:ℕ}(hd:2 ≤ d){A B:ℝ}
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    {S:Set ℤ}{p:ℝ × ℝ}(hp:p ∈ newGapPairs ((d:ℝ)^n) A B S h):
    phaseAngle p.1 ∈ eventualPhaseSet d (n*h) n∧phaseAngle p.2 ∈ eventualPhaseSet d (n*h) n:=by
  obtain ⟨w,i,j,hw,_,_,_,_,_,rfl⟩:=hp
  exact ⟨actual_word_endpoint_eventual hd hBP (w++[i]) (by simpa using hw),
    actual_word_endpoint_eventual hd hAP (w++[j]) (by simpa using hw)⟩

/-- A genuine ray whose normalized phase is outside a gap's open
angular interval cannot land in the open parameter gap. This covers
both actual endpoint phases themselves and all outer phases. -/
theorem actual_ray_landing_avoids_gap {d:ℕ}(hd:2 ≤ d)(E:ExteriorData d)
    {A B α β θ:ℝ}{r c:ℂ}(hAB:B<A+1)(hα:A<α)(hαβ:α<β)(hβ:β<B)
    (hθ:θ ∈ Icc A B)(hOut:θ∉Ioo α β)
    (hL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r))
    (hR:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r))
    (hθL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle θ)) (𝓝[>]0) (𝓝 c)):
    c∉Wake E α β r (parameterStrip E (1,(α+β)/2)):=by
  let C:=Cut E α β r
  let U:=Wake E α β r (parameterStrip E (1,(α+β)/2))
  let W:=Wake E α β r (parameterStrip E (1,(β+α+1)/2))
  have hSpan:β<α+1:=by linarith
  obtain ⟨hU,hW,hDis,_,_,hOpp⟩:=parameter_ray_pair_two_components hd E hαβ hSpan
    (parameterStrip_lands_of_phase hd E hL) (parameterStrip_lands_of_phase hd E hR)
  have hRoot:r ∈ C:=Or.inl ⟨0,le_rfl,by simp [completedParameterRay,extendLanding]⟩
  have hrOut:r∉U:=fun h=>connectedComponentIn_subset _ _ h hRoot
  by_cases he:θ=α
  · have hθL':Tendsto (ParameterRaysCore.rayPt E (phaseAngle θ)) (𝓝[>]0) (𝓝 r):=by rw [he];exact hL
    exact (tendsto_nhds_unique hθL' hθL) ▸ hrOut
  by_cases he':θ=β
  · have hθL':Tendsto (ParameterRaysCore.rayPt E (phaseAngle θ)) (𝓝[>]0) (𝓝 r):=by rw [he'];exact hR
    exact (tendsto_nhds_unique hθL' hθL) ▸ hrOut
  have hSide:θ<α∨β<θ:=by
    by_contra! hn
    have hL':α<θ:=lt_of_le_of_ne hn.1 (Ne.symm he)
    have hR':θ<β:=lt_of_le_of_ne hn.2 he'
    exact hOut ⟨hL',hR'⟩
  have hRayOut:∀ t>0,parameterStrip E (t,θ)∉U:=by
    intro t ht hz
    rcases hSide with h|h
    · have hT:θ+1 ∈ Ioo β (α+1):=⟨by linarith [hθ.1],by linarith⟩
      have hO:=hOpp ⟨(t,θ+1),⟨ht,hT⟩,rfl⟩
      have he:=parameterStrip_turn E t θ 1
      simp only [Int.cast_one] at he
      exact disjoint_left.1 hDis hz (he ▸ hO)
    · have hT:θ ∈ Ioo β (α+1):=⟨h,by linarith [hθ.2]⟩
      exact disjoint_left.1 hDis hz (hOpp ⟨(t,θ),⟨ht,hT⟩,rfl⟩)
  apply hU.isClosed_compl.mem_of_tendsto (parameterStrip_lands_of_phase hd E hθL)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hRayOut t ht

/-- When the exterior sample phase lies in the old open angular
interval, its strict new gap side is exactly the real angular gap. -/
theorem actual_exterior_strict_gap_iff {d:ℕ}(hd:2 ≤ d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A B α β θ:ℝ}{b r:ℂ}(hAB:B<A+1)(hα:A<α)(hαβ:α<β)(hβ:β<B)
    (hθ:θ ∈ Ioo A B)
    (hL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r))
    (hR:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r))
    (hb:b ∈ phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (phaseAngle θ)):
    b ∈ Wake E α β r (parameterStrip E (1,(α+β)/2))↔θ ∈ Ioo α β:=by
  have hSpan:β<α+1:=by linarith
  constructor
  · intro h
    obtain ⟨γ,hγ,hEq⟩:=actual_exterior_phase_inside_wake hd E hE hαβ hSpan hL hR (norm_phaseAngle θ) hb h
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hEq
    have hL:(-1:ℝ)<k:=by linarith [hγ.1,hθ.2,hα,hAB]
    have hR:(k:ℝ)<1:=by linarith [hγ.2,hθ.1,hβ,hAB]
    have hLi:(-1:ℤ)<k:=by exact_mod_cast hL
    have hRi:k<1:=by exact_mod_cast hR
    have hk0:k=0:=by omega
    have he:γ=θ:=by simpa [hk0] using hk
    exact he ▸ hγ
  · intro h
    rw [phaseParameters_eq_ray hd E hE (norm_phaseAngle θ)] at hb
    obtain ⟨t,ht,rfl⟩:=hb
    obtain ⟨_,_,_,_,hIn,_⟩:=parameter_ray_pair_two_components hd E hαβ hSpan
      (parameterStrip_lands_of_phase hd E hL) (parameterStrip_lands_of_phase hd E hR)
    apply hIn
    refine ⟨((d:ℝ)*t,θ),⟨(show 0<(d:ℝ)*t from mul_pos (by positivity) ht),h⟩,?_⟩
    rw [parameterStrip_as_ray hd E,strip_zero_phaseAngle]
    congr 1;field_simp

/-- If a and an exterior b are in the same genuine finite forbidden
complement component, and the complete new gap cut lies in that
forbidden set, their membership in the physical gap wake agrees. -/
theorem actual_same_gap_component {G C:Set ℂ}{a b v:ℂ}
    (hCG:C⊆G)(hb:b ∈ connectedComponentIn Gᶜ a):
    a ∈ connectedComponentIn Cᶜ v↔b ∈ connectedComponentIn Cᶜ v:=by
  have hbC:b ∈ connectedComponentIn Cᶜ a:=connectedComponentIn_mono _ (compl_subset_compl.2 hCG) hb
  constructor
  · intro ha;rw [connectedComponentIn_eq ha];exact hbC
  · intro h
    have he:connectedComponentIn Cᶜ a=connectedComponentIn Cᶜ b:=connectedComponentIn_eq hbC
    rw [connectedComponentIn_eq h,←he]
    exact mem_connectedComponentIn ((connectedComponentIn_nonempty_iff.1 ⟨b,hbC⟩))

end GeneralMultibrot.ActualNarrowGenericGapPositions
end PartActualNarrowGenericGapPositions

section PartActualNarrowConnectivityComplete
/- Actual degree-general narrow satellite survivor connectivity
from true parameter gap exclusion. All physical gap endpoints,
finite itineraries and exceptional points are treated separately;
there is no use of a straightening/tuning homeomorphism or MLC. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowAllowedDigits
open GeneralMultibrot.ActualNarrowExtremeDigits GeneralMultibrot.ActualNarrowAngularIteration
open GeneralMultibrot.ActualNarrowWordGap GeneralMultibrot.ActualNarrowWordPreperiod
open GeneralMultibrot.ActualNarrowParameterGap GeneralMultibrot.ActualNarrowGapCutSystem
open GeneralMultibrot.ActualNarrowFiniteSurvival GeneralMultibrot.ActualNarrowGenericGapPositions
open GeneralMultibrot.ActualNarrowRetainedBoundaryPhase GeneralMultibrot.ActualNarrowFamilyPersistence
open GeneralMultibrot.ActualNarrowCopyCutConnectivity GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualFiniteGapDensity GeneralMultibrot.ActualNarrowExteriorChartAgreement
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutExteriorHorizon
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNarrowConnectivityComplete
set_option maxHeartbeats 4000000

/-- Entire actual narrow survivor locus is compact connected under
its true old repelling characteristic wake profile. No assumption
of connectedness of the survivor locus, or tuning, is used. -/
theorem actual_narrow_copy_connected_from_gate_profile {d n:ℕ}(hd:2 ≤ d)
    {r c₀ q₀:ℂ}{A B:ℝ}{P₀ V₀:Set ℂ}
    (G₀:Gate (n:=n) hd c₀ q₀ A B 1 P₀ V₀)
    (hRoot:∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d r b N=b∧cycleMultiplier d r b N=1)
    (hRA:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hRB:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (hRefWake:c₀ ∈ Wake (canonicalExteriorData d hd) A B r (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2)))
    (hPortrait:∀c ∈ multibrotSet d,c ∈ Wake (canonicalExteriorData d hd) A B r
      (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2))→
      ∃q:ℂ,∃P V:Set ℂ,Gate (n:=n) hd c q A B 1 P V∧1<‖cycleMultiplier d c q n‖)
    {jA jB:ℤ}(hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB):
    IsCompact (actualNarrowCopy hd (canonicalExteriorData d hd) n A B r)∧
    IsConnected (actualNarrowCopy hd (canonicalExteriorData d hd) n A B r):=by
  classical
  let E:=canonicalExteriorData d hd
  let D:ℝ:=(d:ℝ)^n
  let S:=allowedDigits hd c₀ n A B jA jB
  let U:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  let L:=Cut E A B r
  let K:=Limb E A B r (parameterStrip E (1,(A+B)/2))
  let N:=actualNarrowCopy hd E n A B r
  let T:=multibrotSet d∩U
  have hn:=G₀.hn
  have hD:0<D:=by positivity
  have hS:S⊆Icc jA jB:=fun _ h=>h.1
  have hAP:=G₀.hAP
  have hBP:(phaseAngle B)^(d^n)=phaseAngle B:=by
    rw [←phaseAngle_pow];exact (ActualCoLandingPeriod.phaseAngle_eq_iff).2 ⟨jB,by exact_mod_cast hjB⟩
  obtain ⟨hKc,hK,hKM,hrK⟩:=actual_closed_limb hd E hRA hRB (a:=parameterStrip E (1,(A+B)/2))
  have hLine:CutTopology.Line (multibrotSet d) L r:=by
    unfold L Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hRA hRB
  have hrL:r ∈ L:=(show r ∈ multibrotSet d∩L by rw [hLine.2];exact mem_singleton _).2
  have hU:IsOpen U:=hLine.1.isOpen_compl.connectedComponentIn
  have hNroot:r ∈ N:=⟨hKM hrK,Or.inl rfl⟩
  have hNK:N⊆K:=by
    intro z hz
    rcases hz.2 with h|h
    · exact h.symm ▸ hrK
    · exact ⟨hz.1,Or.inl h.1⟩
  have hKnon:K.Nontrivial:=⟨c₀,⟨G₀.hc,Or.inl hRefWake⟩,r,hrK,fun h=>connectedComponentIn_subset _ _ hRefWake (h.symm ▸ hrL)⟩
  have hKinT:∀z ∈ K,z ≠ r→z ∈ T:=by
    intro z hz hne
    refine ⟨hKM hz,?_⟩
    rcases hz.2 with h|h
    · exact h
    · have he:z ∈ multibrotSet d∩L:=⟨hz.1,h⟩
      rw [hLine.2] at he
      exact (hne he).elim
  have hGate:∀c:T,∃q:ℂ,∃P V:Set ℂ,Gate (n:=n) hd (c:ℂ) q A B 1 P V∧1<‖cycleMultiplier d c q n‖:=
    fun c=>hPortrait c c.2.1 c.2.2
  obtain ⟨_,hFirst,hLast⟩:=actual_extreme_digits_selected G₀ hjA hjB
  let I:ℕ→Type:=fun h=>newGapPairs D A B S h
  have hFinite(h:ℕ):Finite (I h):=(actual_new_gap_pairs_finite hd hn G₀.hAB G₀.hB1 hAP hBP hjA hjB hS h).to_subtype
  have hPL(h:ℕ)(p:I h):∃z ∈ N,
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle p.val.1)) (𝓝[>]0) (𝓝 z)∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle p.val.2)) (𝓝[>]0) (𝓝 z):=by
    obtain ⟨w,i,j,_,hw,hi,hj,hij,hNext,hEq⟩:=p.2
    rw [hEq]
    exact actual_new_word_gap_parameter_pair hd G₀ hRoot hRA hRB hPortrait hjA hjB hi hj hij hNext w hw
  let e:∀h:ℕ,I h→ℂ:=fun h p=>Classical.choose (hPL h p)
  have eN(h:ℕ)(p:I h):e h p ∈ N:=(Classical.choose_spec (hPL h p)).1
  have eA(h:ℕ)(p:I h):Tendsto (ParameterRaysCore.rayPt E (phaseAngle p.val.1)) (𝓝[>]0) (𝓝 (e h p)):=(Classical.choose_spec (hPL h p)).2.1
  have eB(h:ℕ)(p:I h):Tendsto (ParameterRaysCore.rayPt E (phaseAngle p.val.2)) (𝓝[>]0) (𝓝 (e h p)):=(Classical.choose_spec (hPL h p)).2.2
  let Gap:∀h:ℕ,I h→Set ℂ:=fun h p=>Wake E p.val.1 p.val.2 (e h p) (parameterStrip E (1,(p.val.1+p.val.2)/2))
  have hBounds(h:ℕ)(p:I h):A<p.val.1∧p.val.1<p.val.2∧p.val.2<B:=
    newGap_pair_bounds hD G₀.hAB G₀.hB1 hjA hjB hS p.2
  have hGapLine(h:ℕ)(p:I h):CutTopology.Line (multibrotSet d) (Cut E p.val.1 p.val.2 (e h p)) (e h p):=by
    unfold Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle _) (norm_phaseAngle _) (eA h p) (eB h p)
  have hGapOpen(h:ℕ)(p:I h):IsOpen (Gap h p):=(hGapLine h p).1.isOpen_compl.connectedComponentIn
  have hGapFront(h:ℕ)(p:I h):K∩frontier (Gap h p)⊆N:=by
    intro z hz
    have hBnd:=hBounds h p
    have hCut:=actual_gap_wake_frontier_subset hd E hBnd.2.1 (by linarith [hBnd.1,hBnd.2.2,G₀.hB1]) (eA h p) (eB h p) hz.2
    have he:z ∈ multibrotSet d∩Cut E p.val.1 p.val.2 (e h p):=⟨hKM hz.1,hCut⟩
    rw [(hGapLine h p).2] at he
    exact (mem_singleton_iff.1 he).symm ▸ eN h p
  let FH:ℕ→Set ℂ:=fun h=>eventualForbidden d hd (n*h+1+n+n) n
  have hFfinite(h:ℕ):(K∩FH h).Finite:=(eventualForbidden_finite_on_M hd hn).subset (inter_subset_inter_left _ hKM)
  have hGapCut(h:ℕ)(p:I h):Cut E p.val.1 p.val.2 (e h p)⊆FH h:=by
    have hP:=actual_gap_pair_phases_eventual hd hAP hBP p.2
    have hMono: n*h ≤ n*h+1+n+n:=by omega
    have hPhA:=eventualPhaseSet_of_early_periodicity (j:=n*h) hMono hP.1.1 hP.1.2
    have hPhB:=eventualPhaseSet_of_early_periodicity (j:=n*h) hMono hP.2.1 hP.2.2
    exact union_subset
      (actual_cut_ray_in_eventualForbidden hd E (canonicalExteriorData_eq d hd) hPhA (eA h p))
      (actual_cut_ray_in_eventualForbidden hd E (canonicalExteriorData_eq d hd) hPhB (eB h p))
  have hGen(h:ℕ)(hh:0<h)(a:ℂ)(ha:a ∈ T)(haOff:a∉FH h):
      ∃θ ∈ Ioo A B,
        ((∀k<h,criticalOrbit d a (n*k+1) ∈ narrowPuzzle hd a n A B)↔θ ∈ angularCore D A B S h)∧
        (∀w:List ℤ,w.length ≤ h→(∀i ∈ w,i ∈ S)→θ ≠ wordAngle D w A∧θ ≠ wordAngle D w B)∧
        (∀p:I h,a ∈ Gap h p↔θ ∈ Ioo p.val.1 p.val.2):=by
    obtain ⟨q,P,V,G,hRep⟩:=hGate ⟨a,ha⟩
    obtain ⟨b,θ,hθ,hbG,hbPhase,hEquiv⟩:=actual_generic_finite_survival_angle G hBP hRA hRB ha.2 hjA hjB h hh haOff
    have hDigits:=allowed_digits_same G₀ G jA jB
    have hEqS:allowedDigits hd a n A B jA jB=S:=hDigits.symm
    have hCrit(k:ℕ):criticalOrbit d a (n*k+1)=((criticalIter d a)^[n])^[k] a:=by
      change (criticalIter d a)^[n*k+1] 0=_
      rw [iterate_succ_apply,PolynomialCovering.criticalIter_zero (by omega:0<d),iterate_mul]
    have hbOff:b∉FH h:=connectedComponentIn_subset _ _ hbG
    refine ⟨θ,hθ,?_,?_,?_⟩
    · simpa only [hCrit,hEqS] using hEquiv
    · intro w hw wS
      constructor
      · intro he
        have hPh:=actual_word_endpoint_eventual hd hAP w hw
        have hPh':phaseAngle θ ∈ eventualPhaseSet d (n*h+1+n+n) n:=by
          rw [he];exact eventualPhaseSet_of_early_periodicity (j:=n*h) (by omega) hPh.1 hPh.2
        apply hbOff
        exact Or.inr (mem_iUnion.2 ⟨⟨phaseAngle θ,hPh'⟩,subset_closure hbPhase⟩)
      · intro he
        have hPh:=actual_word_endpoint_eventual hd hBP w hw
        have hPh':phaseAngle θ ∈ eventualPhaseSet d (n*h+1+n+n) n:=by
          rw [he];exact eventualPhaseSet_of_early_periodicity (j:=n*h) (by omega) hPh.1 hPh.2
        apply hbOff
        exact Or.inr (mem_iUnion.2 ⟨⟨phaseAngle θ,hPh'⟩,subset_closure hbPhase⟩)
    · intro p
      have hBnd:=hBounds h p
      exact (actual_same_gap_component (hGapCut h p) hbG).trans
        (actual_exterior_strict_gap_iff hd E (canonicalExteriorData_eq d hd) G₀.hB1 hBnd.1 hBnd.2.1 hBnd.2.2 hθ (eA h p) (eB h p) hbPhase)
  have hGapBad(h:ℕ)(hh:0<h)(a:ℂ)(ha:a ∈ T)(haOff:a∉FH h)
      (hFail:∃k<h,criticalOrbit d a (n*k+1)∉narrowPuzzle hd a n A B):∃p:I h,a ∈ Gap h p:=by
    obtain ⟨θ,hθ,hEq,hEnd,hSide⟩:=hGen h hh a ha haOff
    obtain ⟨k,hk,hBad⟩:=hFail
    have hNo:θ∉angularCore D A B S h:=fun h=>hBad ((hEq.2 h) k hk)
    obtain ⟨w,i,j,hw,hWS,hi,hj,hij,hNext,hL,hR⟩:=ActualFiniteAffineGapCoverage.finite_gap_coverage
      hD G₀.hAB hjA hjB hS hFirst hLast (angularCore D A B S) (wordAngle D) rfl (fun _=>rfl) (fun _=>rfl) (fun _ _ _=>rfl)
      h hθ hNo hEnd
    let p:I h:=⟨(wordAngle D (w++[i]) B,wordAngle D (w++[j]) A),⟨w,i,j,hw,hWS,hi,hj,hij,hNext,rfl⟩⟩
    exact ⟨p,(hSide p).2 ⟨hL,hR⟩⟩
  have hGapGood(h:ℕ)(hh:0<h)(a:ℂ)(ha:a ∈ T)(haOff:a∉FH h)
      (hGood:∀k<h,criticalOrbit d a (n*k+1) ∈ narrowPuzzle hd a n A B):∀p:I h,a∉Gap h p:=by
    obtain ⟨θ,hθ,hEq,_,hSide⟩:=hGen h hh a ha haOff
    have hθCore:=hEq.1 hGood
    intro p hp
    have hθGap:θ ∈ Ioo p.val.1 p.val.2:=(hSide p).1 hp
    obtain ⟨w,i,j,hw,hWS,hi,hj,hij,hNext,he⟩:=p.2
    rw [he] at hθGap
    have hDis:=actual_word_new_gap_disjoint hD G₀.hAB G₀.hB1 hjA hjB hS hi hj hij hNext w hWS
    exact disjoint_left.1 hDis hθGap (angularCore_antitone hD hjA hjB hS hw hθCore)
  have hAllRetain(h:ℕ)(p:I h):N⊆(Gap h p)ᶜ:=by
    have hh:0<h:=by
      obtain ⟨w,i,j,hw,_⟩:=p.2;omega
    have hBnd:=hBounds h p
    intro x hx
    by_cases he:x=r
    · subst x
      exact actual_ray_landing_avoids_gap hd E G₀.hB1 hBnd.1 hBnd.2.1 hBnd.2.2 ⟨le_rfl,G₀.hAB.le⟩
        (fun h=>not_lt_of_ge hBnd.1.le h.1) (eA h p) (eB h p) hRA
    · have hxT:x ∈ T:=hKinT x (hNK hx) he
      have hRec:∀k:ℕ,criticalOrbit d x (n*k+1) ∈ closure (narrowPuzzle hd x n A B):=(hx.2.resolve_left he).2
      obtain ⟨q,P,V,G,hRep⟩:=hGate ⟨x,hxT⟩
      have hCrit(k:ℕ):criticalOrbit d x (n*k+1)=((criticalIter d x)^[n])^[k] x:=by
        change (criticalIter d x)^[n*k+1] 0=_
        rw [iterate_succ_apply,PolynomialCovering.criticalIter_zero (by omega:0<d),iterate_mul]
      by_cases hBoundary:∃k:ℕ,criticalOrbit d x (n*k+1)∉narrowPuzzle hd x n A B
      · have hDigits:=allowed_digits_same G₀ G jA jB
        obtain ⟨θ,hθ,hAll,hRay⟩:=actual_boundary_survivor_retained_phase G hjA hjB
          (by simpa only [hCrit] using hRec) (by simpa only [hCrit] using hBoundary)
        have hθCore:θ ∈ closure (angularCore D A B S h):=by simpa only [←hDigits] using hAll h
        have hθOut:θ∉Ioo p.val.1 p.val.2:=by
          intro h
          obtain ⟨w,i,j,hw,hWS,hi,hj,hij,hNext,he'⟩:=p.2
          rw [he'] at h
          have hDis:=actual_word_new_gap_disjoint hD G₀.hAB G₀.hB1 hjA hjB hS hi hj hij hNext w hWS
          have hθC:=closure_mono (angularCore_antitone hD hjA hjB hS hw) hθCore
          exact disjoint_left.1 (hDis.closure_right isOpen_Ioo) h hθC
        exact actual_ray_landing_avoids_gap hd E G₀.hB1 hBnd.1 hBnd.2.1 hBnd.2.2 hθ hθOut (eA h p) (eB h p) hRay
      · have hGood:∀k<h,criticalOrbit d x (n*k+1) ∈ narrowPuzzle hd x n A B:=fun k hk=>by by_contra h;exact hBoundary ⟨k,h⟩
        obtain ⟨O,hO,hxO,hLocal⟩:=actual_gate_family_local_survival hd hn (T:=T) inter_subset_left G₀.hAB G₀.hB1 hAP hBP G₀.hAM hGate h hxT hGood
        apply no_gap_of_local_generic_survival hK.isPreconnected hKnon (hFfinite h) (hNK hx) (hGapOpen h p) (hO.inter hU) ⟨hxO,hxT.2⟩
        intro y hy
        have hyT:y ∈ T:=⟨hKM hy.1.1,hy.2.2⟩
        have hyOff:y∉FH h:=fun hg=>hy.1.2 ⟨hy.1.1,hg⟩
        exact hGapGood h hh y hyT hyOff (hLocal y ⟨hyT,hy.2.1⟩) p
  apply connected_of_retained_cut_separation hKM hK hKc hNK ⟨r,hNroot⟩
  intro x hx hxN
  have hxne:x ≠ r:=fun h=>hxN (h.symm ▸ hNroot)
  have hxT:x ∈ T:=hKinT x hx hxne
  have hFail:∃k:ℕ,criticalOrbit d x (n*k+1)∉closure (narrowPuzzle hd x n A B):=by
    by_contra! h
    exact hxN ⟨hxT.1,Or.inr ⟨hxT.2,h⟩⟩
  obtain ⟨k,hk⟩:=hFail
  let h:=k+1
  have hh:0<h:=by omega
  obtain ⟨O,hO,hxO,hLocal⟩:=actual_gate_family_local_failure hd hn (T:=T) inter_subset_left G₀.hAB G₀.hB1 hAP hBP G₀.hAM hGate k hxT hk
  letI:Finite (I h):=hFinite h
  obtain ⟨p,hxGap⟩:=finite_gap_of_local_generic_failure hK.isPreconnected hKnon (hFfinite h) (Gap h) (hGapOpen h) (hGapFront h)
    hx hxN (hO.inter hU) ⟨hxO,hxT.2⟩ (fun y hy=>by
      have hyT:y ∈ T:=⟨hKM hy.1.1,hy.2.2⟩
      have hyOff:y∉FH h:=fun hg=>hy.1.2 ⟨hy.1.1,hg⟩
      have hBad:criticalOrbit d y (n*k+1)∉narrowPuzzle hd y n A B:=fun hm=>hLocal y ⟨hyT,hy.2.1⟩ (subset_closure hm)
      exact hGapBad h hh y hyT hyOff ⟨k,by omega,hBad⟩)
  have hBnd:=hBounds h p
  have heq:=actual_gap_retained_side_complement hd E hBnd.2.1
    (show p.val.2<p.val.1+1 by linarith [hBnd.1,hBnd.2.2,G₀.hB1]) (eA h p) (eB h p)
  refine ⟨Cut E p.val.1 p.val.2 (e h p),e h p,parameterStrip E (1,(p.val.2+p.val.1+1)/2),hGapLine h p,?_,?_⟩
  · rw [heq]
    exact hAllRetain h p
  · rw [heq]
    exact fun he=>he hxGap

end GeneralMultibrot.ActualNarrowConnectivityComplete
end PartActualNarrowConnectivityComplete

section PartActualSatelliteNarrowConnected
/- Actual general-degree satellite narrow-copy compact connectivity
under the genuine all-wake characteristic marks already verified
for the dynamical return geometry. The normalized chart choice
is immaterial. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowConnectivityComplete GeneralMultibrot.ActualNarrowExteriorChartAgreement
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualFullWakeNarrowReturn
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.PeriodicParameterExclusion
namespace GeneralMultibrot.ActualSatelliteNarrowConnected
set_option maxHeartbeats 2200000

/-- All true actual satellite narrow-copy points form one compact
connected parameter subset for every integer degree d ≥ 2. This
uses the verified actual full old characteristic profile and
genuine parabolic satellite root, not a straightening map. -/
theorem actual_satellite_narrow_copy_connected {d p q:ℕ}(hd:2 ≤ d)(hq:2 ≤ q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a ∈ multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1<‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A ∈ landingAngles d hd a x)(hB:B ∈ landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(p*q))=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q ≤ j)
    (hMin:∀j:ℕ,∀α β,α ∈ landingAngles d hd a (orbitPoint d a x j)→
      β ∈ landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A ≤ β-α)
    (hEx:∀j:ℕ,∀α ∈ landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a ∈ Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B))
    (hRoot:∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d r b N=b∧cycleMultiplier d r b N=1):
    IsCompact (actualNarrowCopy hd E (p*q) A B r)∧IsConnected (actualNarrowCopy hd E (p*q) A B r):=by
  let E':=canonicalExteriorData d hd
  have hE':∀c,E'.chart c=parameterPhi d hd c:=canonicalExteriorData_eq d hd
  have hA':Tendsto (ParameterRaysCore.rayPt E' (phaseAngle A)) (𝓝[>]0) (𝓝 r):=by
    apply hrA.2.2.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_exterior_ray_data_agree hd E E' hE hE' (norm_phaseAngle A) ht
  have hB':Tendsto (ParameterRaysCore.rayPt E' (phaseAngle B)) (𝓝[>]0) (𝓝 r):=by
    apply hrB.2.2.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_exterior_ray_data_agree hd E E' hE hE' (norm_phaseAngle B) ht
  have hWake:Wake E A B r (parameterStrip E (1,(A+B)/2))=
      Wake E' A B r (parameterStrip E' (1,(A+B)/2)):=by
    unfold Wake Cut
    rw [actual_closed_ray_data_agree hd E E' hE hE' A r,
      actual_closed_ray_data_agree hd E E' hE hE' B r,
      actual_parameter_strip_data_agree hd E E' hE hE' (t:=1) (θ:=(A+B)/2) one_pos]
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  have hGate:∀c ∈ multibrotSet d,c ∈ Wake E' A B r (parameterStrip E' (1,(A+B)/2))→
      ∃y:ℂ,∃P V:Set ℂ,Gate (n:=p*q) hd c y A B 1 P V∧1<‖cycleMultiplier d c y (p*q)‖:=by
    intro c hc hcW
    obtain ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,hyEx,hyAvoid⟩:=
      actual_wake_satellite_characteristic_full hd hq E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW hc (hWake.symm ▸ hcW)
    have hFix:orbitPoint d c y (p*q)=y:=by
      unfold orbitPoint
      rw [iterate_mul]
      exact Function.iterate_fixed (show (criticalIter d c)^[p] y=y from hy.periodic.2) q
    have hRepN:1<‖cycleMultiplier d c y (p*q)‖:=by
      rw [cycleMultiplier_multiple hy.periodic q,norm_pow]
      exact one_lt_pow₀ hyRep (by omega:q ≠ 0)
    obtain ⟨P,V,G⟩:=actual_gate_exists hd hn hc hAB hB1 one_pos hyA hyB hAP hAM hFix hRepN hcS hyEx hyAvoid
    exact ⟨y,P,V,G,hRepN⟩
  have haW':a ∈ Wake E' A B r (parameterStrip E' (1,(A+B)/2)):=hWake ▸ haW
  obtain ⟨y,P,V,G₀,_⟩:=hGate a ha haW'
  have hφA:phaseAngle ((d:ℝ)^(p*q)*A)=phaseAngle A:=by rw [←Nat.cast_pow,phaseAngle_pow];exact hAP
  have hφB:phaseAngle ((d:ℝ)^(p*q)*B)=phaseAngle B:=by rw [←Nat.cast_pow,phaseAngle_pow];exact hBP
  obtain ⟨jA,hjA⟩:=phaseAngle_eq_iff.1 hφA
  obtain ⟨jB,hjB⟩:=phaseAngle_eq_iff.1 hφB
  have h:=actual_narrow_copy_connected_from_gate_profile hd G₀ hRoot hA' hB' haW' hGate hjA hjB
  rw [actual_narrow_locus_data_agree hd E E' hE hE' (p*q) A B r]
  exact h

end GeneralMultibrot.ActualSatelliteNarrowConnected
end PartActualSatelliteNarrowConnected
