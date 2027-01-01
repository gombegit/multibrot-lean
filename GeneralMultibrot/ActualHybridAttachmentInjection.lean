/-
Private general-degree Multibrot.
End-to-end genuine excluded-side injection for an actual critical
child strip boundary pair: source two-sided material is established
by the actual regular return, the intrinsic inverse sheet is selected
by its exact two ray phases and landing vertex, and the physical
inward child witness selects the correct excluded side.
-/
module
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualHybridMarkedInverseSectors
public import GeneralMultibrot.ActualHybridExcludedAttachment
public import GeneralMultibrot.ActualFixedSectorComplements

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualHybridMarkedInverseSectors GeneralMultibrot.ActualHybridExcludedAttachment
noncomputable section
namespace GeneralMultibrot.ActualHybridAttachmentInjection
set_option maxHeartbeats 2000000

theorem inside_shift {d:ℕ} (hd:2≤d) (c b:ℂ) (A B:ℝ) (k:ℤ) :
    inside hd c b (A+k) (B+k)=inside hd c b A B:=gapSector_int_shift hd c b A B k

theorem outside_shift {d:ℕ} (hd:2≤d) (c b:ℂ) (A B:ℝ) (k:ℤ) :
    outside hd c b (A+k) (B+k)=outside hd c b A B:=by
  change connectedComponentIn (actualClosedRay hd c (A+k) b∪actualClosedRay hd c (B+k) b)ᶜ _=
    connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ _
  rw [←opposite_sector_eq hd c b (A+k) (B+k),←opposite_sector_eq hd c b A B,
    show A+(k:ℝ)+1=A+1+k by ring,gapSector_int_shift]

theorem inside_swap {d:ℕ} (hd:2≤d) (c b:ℂ) (A B:ℝ) :
    inside hd c b B (A+1)=outside hd c b A B:=opposite_sector_eq hd c b A B

theorem outside_swap {d:ℕ} (hd:2≤d) (c b:ℂ) (A B:ℝ) :
    outside hd c b B (A+1)=inside hd c b A B:=by
  change connectedComponentIn (actualClosedRay hd c B b∪actualClosedRay hd c (A+1) b)ᶜ _=
    gapSector hd c b A B
  rw [←opposite_sector_eq hd c b B (A+1)]
  simpa only [Int.cast_one] using gapSector_int_shift hd c b A B 1

/-- Source regular pair two-sided material for unordered marked
images, including arbitrary integer normalization of both real rays. -/
theorem actual_marked_pair_two_sided_of_approach {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c b z:ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c n)
    (hz:z∈littleFill L) (hF:(criticalIter d c)^[n] z=b)
    (hReg:deriv ((criticalIter d c)^[n]) z≠0)
    {A B α β:ℝ} (hAB:A<B) (hB1:B<A+1) (hαβ:α<β) (hβ1:β<α+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hα:α∈landingAngles d hd c z) (hβ:β∈landingAngles d hd c z)
    (hLift:((phaseAngle α)^(d^n)=phaseAngle A∧(phaseAngle β)^(d^n)=phaseAngle B)∨
      ((phaseAngle α)^(d^n)=phaseAngle B∧(phaseAngle β)^(d^n)=phaseAngle A))
    (hU:b∈closure (littleFill L∩inside hd c b A B))
    (hW:b∈closure (littleFill L∩outside hd c b A B)) :
    z∈closure (littleFill L∩inside hd c z α β)∧
      z∈closure (littleFill L∩outside hd c z α β) := by
  let D:ℝ:=(d:ℝ)^n
  have hDirect {X Y:ℝ} (hXY:X<Y) (hY1:Y<X+1)
      (hX:X∈landingAngles d hd c b) (hY:Y∈landingAngles d hd c b)
      (hαX:(phaseAngle α)^(d^n)=phaseAngle X) (hβY:(phaseAngle β)^(d^n)=phaseAngle Y)
      (hU':b∈closure (littleFill L∩inside hd c b X Y))
      (hW':b∈closure (littleFill L∩outside hd c b X Y)) :
      z∈closure (littleFill L∩inside hd c z α β)∧
      z∈closure (littleFill L∩outside hd c z α β) := by
    have hPhase:phaseAngle (D*α)=phaseAngle X:=by
      rw [show D=((d^n:ℕ):ℝ) by simp [D],phaseAngle_pow];exact hαX
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hPhase
    let R:=Y+(k:ℝ)
    have hR:D*α<R:=by rw [hk];dsimp [R];linarith
    have hR1:R<D*α+1:=by rw [hk];dsimp [R];linarith
    have hβR:phaseAngle (D*β)=phaseAngle R:=by
      rw [show D=((d^n:ℕ):ℝ) by simp [D],phaseAngle_pow,show R=Y+(k:ℝ) from rfl,phaseAngle_add_int];exact hβY
    have hDα:D*α∈landingAngles d hd c b:=by rw [hk];exact landingAngles_add_int hX k
    have hRland:R∈landingAngles d hd c b:=landingAngles_add_int hY k
    have hSU:inside hd c b (D*α) R=inside hd c b X Y:=by rw [hk,show R=Y+(k:ℝ) from rfl,inside_shift]
    have hSW:outside hd c b (D*α) R=outside hd c b X Y:=by rw [hk,show R=Y+(k:ℝ) from rfl,outside_shift]
    have hU0:b∈closure (littleFill L∩inside hd c b (D*α) R):=by rwa [hSU]
    have hW0:b∈closure (littleFill L∩outside hd c b (D*α) R):=by rwa [hSW]
    exact actual_little_fill_regular_pair_two_sided hd hn hc L hz hαβ hβ1 hR hR1 hβR hα hβ hDα hRland hF hReg hU0 hW0
  rcases hLift with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact hDirect hAB hB1 hA hB h1 h2 hU hW
  · have hA1:A+1∈landingAngles d hd c b:=by simpa using landingAngles_add_int hA 1
    have hTurn:phaseAngle (A+1)=phaseAngle A:=by simpa using phaseAngle_add_int A 1
    exact hDirect hB1 (show A+1<B+1 by linarith) hB hA1 h1 (hTurn.symm ▸ h2)
      (by rwa [inside_swap]) (by rwa [outside_swap])

/-- True excluded side of a child's actual regular pair has injective
old return on the parent little fill. The marked target sector in
the model is the complementary characteristic sector, hence misses
the model critical value. Actual inward child material maps into
the OTHER model side, expressed by the witness hChild. -/
theorem actual_hybrid_critical_child_excluded_injection {d n q:ℕ} (hd:2≤d)
    (hn:0<n) (hq:0<q) {c a b z:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    (L:LittleReturn d c n) {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hOpen:∀ W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀w∈V0,J ((criticalIter d c)^[n] w)=criticalIter d a (J w))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    (hz:z∈littleFill L) (hF:(criticalIter d c)^[n] z=b) (hReg:deriv ((criticalIter d c)^[n]) z≠0)
    (hbca:J b≠a)
    {A B P Q α β:ℝ} (hAB:A<B) (hB1:B<A+1) (hαβ:α<β) (hβ1:β<α+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(n*q))=phaseAngle B)
    (hα:α∈landingAngles d hd c z) (hβ:β∈landingAngles d hd c z)
    (hLift:((phaseAngle α)^(d^n)=phaseAngle A∧(phaseAngle β)^(d^n)=phaseAngle B)∨
      ((phaseAngle α)^(d^n)=phaseAngle B∧(phaseAngle β)^(d^n)=phaseAngle A))
    (hPQ:P<Q) (hQ1:Q<P+1)
    (hP:P∈landingAngles d hd a (J b)) (hQ:Q∈landingAngles d hd a (J b))
    (hAL:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P)))
    (hBL:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))
    (hS:a∉inside hd a (J b) P Q)
    (hU:b∈closure (littleFill L∩inside hd c b A B))
    (hW:b∈closure (littleFill L∩outside hd c b A B))
    (hChild:∃w∈littleFill L∩inside hd c z α β,J ((criticalIter d c)^[n] w)∉inside hd a (J b) P Q) :
    InjOn ((criticalIter d c)^[n]) (littleFill L∩outside hd c z α β) := by
  let K:=littleFill L
  have hKG:K⊆filledJuliaSet d c:=by
    intro x hx
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,x,hx,rfl⟩)
  have hKV':K⊆L.V:=(littleFill_subset_U L).trans (subset_closure.trans L.closureIn)
  obtain ⟨hZu,hZw⟩:=actual_marked_pair_two_sided_of_approach hd hn hc L hz hF hReg hAB hB1 hαβ hβ1
    hA hB hα hβ hLift hU hW
  have hPhys:(K∩inside hd c z α β).Nonempty∧(K∩outside hd c z α β).Nonempty:=by
    obtain ⟨u,hu,_⟩:=Metric.mem_closure_iff.mp hZu 1 zero_lt_one
    obtain ⟨v,hv,_⟩:=Metric.mem_closure_iff.mp hZw 1 zero_lt_one
    exact ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  have hInv:∃ p r:ℝ,p<r∧r<p+1∧p∈landingAngles d hd a (J z)∧r∈landingAngles d hd a (J z)∧
      ((Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,α)))) (𝓝[>] 0) (𝓝 (phaseAngle p))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,β)))) (𝓝[>] 0) (𝓝 (phaseAngle r)))∨
       (Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,α)))) (𝓝[>] 0) (𝓝 (phaseAngle r))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,β)))) (𝓝[>] 0) (𝓝 (phaseAngle p))))∧
      BijOn (criticalIter d a) (inside hd a (J z) p r) (inside hd a (J b) P Q):=by
    rcases hLift with ⟨h1,h2⟩|⟨h1,h2⟩
    · obtain ⟨j,hpr,hr1,hp,hr,hαL,hβL,hBij⟩:=actual_hybrid_marked_inverse_sector hd hn hq hc ha L hJc hJi hVo hKV hVU hConj hImg hz hF hbca hAP hBP
        hα hβ h1 h2 hPQ hQ1 hP hQ hAL hBL hS
      exact ⟨_,_,hpr,hr1,hp,hr,Or.inl ⟨hαL,hβL⟩,hBij⟩
    · obtain ⟨j,hpr,hr1,hp,hr,hβL,hαL,hBij⟩:=actual_hybrid_marked_inverse_sector hd hn hq hc ha L hJc hJi hVo hKV hVU hConj hImg hz hF hbca hAP hBP
        hβ hα h2 h1 hPQ hQ1 hP hQ hAL hBL hS
      exact ⟨_,_,hpr,hr1,hp,hr,Or.inr ⟨hαL,hβL⟩,hBij⟩
  obtain ⟨p,r,hpr,hr1,hp,hr,hLimits,hBij⟩:=hInv
  have hCorr:=actual_unordered_hybrid_sector_correspondence hd hc ha hαβ hβ1 hpr hr1 hα hβ
    (littleFill_isCompact L) hz hKG L.Vopen hKV' hJc hJi hOpen hImg hp hr hLimits hPhys
  have hChild':∃w∈K∩inside hd c z α β,criticalIter d a (J w)∉inside hd a (J b) P Q:=by
    obtain ⟨w,hw,hwF⟩:=hChild
    refine ⟨w,hw,?_⟩
    rwa [←hConj w (hKV hw.1)]
  exact (actual_excluded_attachment_return_injective hd hKV' hJi (fun w hw=>hConj w (hKV hw)) hCorr hBij hChild').2

end GeneralMultibrot.ActualHybridAttachmentInjection
