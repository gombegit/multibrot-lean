/-
Private general-degree Multibrot.
Exact complete family of lifted physical ray pairs on the boundary of
each actual raw value-phase strip. The source is the true full component
under the remaining polynomial iterate. No survivor assertion is made
at intermediate residues.
-/
module
public import GeneralMultibrot.ActualCompletedBoundaryLifts
public import GeneralMultibrot.ActualRawSectorTarget
public import GeneralMultibrot.ActualCharacteristicGapWidth
public import GeneralMultibrot.ActualOldStarCells

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualCompletedBoundaryLifts GeneralMultibrot.ActualBoundaryFiberCount
open GeneralMultibrot.ActualMarkedRaySheet GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.LittleCycleDynamics
open Classical
noncomputable section
namespace GeneralMultibrot.ActualRawBoundaryPairs
set_option maxHeartbeats 2300000

abbrev χ (d:ℕ) (hd:2≤d) : ℂ × ℂ → ℂ := fun p=>globalChi d hd p.1 p.2

/-- Every truncated target ray point lies on the actual frontier. -/
theorem target_ray_segment {d:ℕ} (hd:2≤d) {c q:ℂ} (hc:c∈multibrotSet d)
    {A B H:ℝ} (hH:0<H) (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    {v:ℂ} (hv:v=stripExp (0,A)∨v=stripExp (0,B)) {t:ℝ} (ht:t∈Icc 0 H) :
    extendLanding (rayPt (χ d hd) c v) q t∈frontier (sectorBelow hd c A B H q) := by
  change _∈frontier (_∩{z | greenPotential d c z<H})
  rw [actual_truncated_sector_frontier_eq hd hc hH hAB hB1 hA hB,
    capJordan_eq_three_arcs hd c (q:=q) hH hAB]
  rcases hv with rfl|rfl
  · exact Or.inl (Or.inl ⟨t,ht,by simp only [completedRay,physicalStrip_as_ray]⟩)
  · exact Or.inr ⟨t,ht,by simp only [completedRay,physicalStrip_as_ray]⟩

/-- The actual target frontier is regular at all its preimages once
its sole filled-set boundary mark is not postcritical. -/
theorem target_frontier_regular {d n:ℕ} (hd:2≤d) {c q:ℂ} (hc:c∈multibrotSet d)
    {A B H:ℝ} (hH:0<H) (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    (hReg:q∉criticalValueSet d c n) :
    ∀ z,(criticalIter d c)^[n] z∈frontier (sectorBelow hd c A B H q)→
      deriv ((criticalIter d c)^[n]) z≠0 := by
  intro z hz
  apply iterate_deriv_ne_zero hd c n
  change (criticalIter d c)^[n] z∈frontier (_∩{w | greenPotential d c w<H}) at hz
  rw [actual_truncated_sector_frontier_eq hd hc hH hAB hB1 hA hB,
    capJordan_eq_three_arcs hd c (q:=q) hH hAB] at hz
  let y:=(criticalIter d c)^[n] z
  have hRec {a:ℝ} (h:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 q))
      {t:ℝ} (ht:0≤t) (he:completedRay hd c a q t=y) :
      y∉criticalValueSet d c n := by
    rcases ht.eq_or_lt with ht0|ht0
    · subst t
      have e:q=y:=by simpa [completedRay,extendLanding] using he
      exact e ▸ hReg
    · have hh:=completedRay_green hd hc h t ht
      have hy:greenPotential d c y=t:=he ▸ hh
      apply not_mem_criticalValueSet_of_green_gt hd c n
      rw [greenPotential_zero_of_mem hd hc,mul_zero,hy]
      exact ht0
  rcases hz with (⟨t,ht,he⟩|⟨⟨t,θ⟩,⟨ht,hθ⟩,he⟩)|⟨t,ht,he⟩
  · exact hRec hA ht.1 he
  · change t=H at ht
    subst t
    apply not_mem_criticalValueSet_of_green_gt hd c n
    rw [greenPotential_zero_of_mem hd hc,mul_zero,←he,physicalStrip_green hd hc (q:=(H,θ)) hH]
    exact hH
  · exact hRec hB ht.1 he

/-- All selected lifted ray segments are captured by the closed physical
source component, even when the chosen vertex or the given intersecting
point is on its boundary. -/
theorem capture_completed_ray_lift {d n:ℕ} (hd:2≤d) {c q:ℂ} (hc:c∈multibrotSet d)
    {A B H:ℝ} (hH:0<H) (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    (hReg:q∉criticalValueSet d c n)
    {a x u v:ℂ} (hu:‖u‖=1) (huv:u^(d^n)=v)
    (hv:v=stripExp (0,A)∨v=stripExp (0,B))
    (hx:(criticalIter d c)^[n] x=q)
    (hLand:Tendsto (rayPt (χ d hd) c u) (𝓝[>] 0) (𝓝 x))
    {T:ℝ} (hT:0≤T) (hTH:(d:ℝ)^n*T≤H)
    (hMeet:((extendLanding (rayPt (χ d hd) c u) x '' Icc 0 T)∩
      closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a)).Nonempty) :
    extendLanding (rayPt (χ d hd) c u) x '' Icc 0 T⊆
      closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a) := by
  let V:=sectorBelow hd c A B H q
  let D:=extendLanding (rayPt (χ d hd) c u) x '' Icc 0 T
  have hV:TauCeti.IsJordanDomain V := actual_truncated_sector_jordan_domain hd hc hH hAB hB1 hA hB
  have hD:IsPreconnected D := isPreconnected_Icc.image _
    (continuous_extendLanding (continuousOn_ray hd (globalChart d hd) hc hu) hLand).continuousOn
  have hSub:D⊆((criticalIter d c)^[n])⁻¹' closure V := by
    rintro z ⟨t,ht,rfl⟩
    change (criticalIter d c)^[n] (extendLanding (rayPt (χ d hd) c u) x t)∈closure V
    apply frontier_subset_closure
    have hdt:((d:ℝ)^n*t)∈Icc 0 H := by
      have hdR:0≤(d:ℝ)^n := by positivity
      exact ⟨mul_nonneg hdR ht.1,(mul_le_mul_of_nonneg_left ht.2 hdR).trans hTH⟩
    have hh:=target_ray_segment hd hc hH hAB hB1 hA hB hv hdt
    rcases ht.1.eq_or_lt with he|he
    · subst t
      simpa [extendLanding,hx] using hh
    · have hdt0:0<(d:ℝ)^n*t:=by positivity
      simpa [extendLanding,he,hdt0,map_iterate_ray hd (globalChart d hd) hc hu he,huv] using hh
  exact closed_inverse_connected_capture hd c hV.isOpen (jordan_traceConnected hV)
    (target_frontier_regular hd hc hH hAB hB1 hA hB hReg) hD hSub hMeet

/-- The complete true ray-pair boundary list of an intermediate
physical strip, indexed by its actual selected regular boundary fiber.
Both arms are forced by the exact polynomial ray lift. -/
theorem actual_raw_boundary_pairs {d n:ℕ} (hd:2≤d) {c q:ℂ} (hc:c∈multibrotSet d)
    {A B H:ℝ} (hH:0<H) (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    (hReg:q∉criticalValueSet d c n) (a:ℂ) :
    let V:=sectorBelow hd c A B H q
    let W:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a
    let X:={x:ℂ // x∈closure W∧(criticalIter d c)^[n] x=q}
    ∃ α β:X→ℂ,
      (∀ x,‖α x‖=1 ∧ ‖β x‖=1 ∧ α x≠β x ∧
        (α x)^(d^n)=stripExp (0,A) ∧ (β x)^(d^n)=stripExp (0,B) ∧
        Tendsto (rayPt (χ d hd) c (α x)) (𝓝[>] 0) (𝓝 x.1) ∧
        Tendsto (rayPt (χ d hd) c (β x)) (𝓝[>] 0) (𝓝 x.1)) ∧
      (∀ x,Disjoint W (closedRay (χ d hd) c (α x) x.1∪closedRay (χ d hd) c (β x) x.1)) ∧
      frontier W⊆{z:ℂ | H/(d:ℝ)^n≤greenPotential d c z}∪
        ⋃ x:X,closedRay (χ d hd) c (α x) x.1∪closedRay (χ d hd) c (β x) x.1 := by
  dsimp only
  let F:ℂ→ℂ := (criticalIter d c)^[n]
  let V:=sectorBelow hd c A B H q
  let W:=connectedComponentIn (F⁻¹' V) a
  let X:={x:ℂ // x∈closure W∧F x=q}
  let vA:=stripExp (0,A)
  let vB:=stripExp (0,B)
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D:=by dsimp [D];positivity
  have hvA:‖vA‖=1:=by simp [vA,stripExp_norm]
  have hvB:‖vB‖=1:=by simp [vB,stripExp_norm]
  have hAv:Tendsto (rayPt (χ d hd) c vA) (𝓝[>] 0) (𝓝 q) := by
    simpa only [physicalStrip_as_ray] using hA
  have hBv:Tendsto (rayPt (χ d hd) c vB) (𝓝[>] 0) (𝓝 q) := by
    simpa only [physicalStrip_as_ray] using hB
  obtain ⟨eA,heA⟩:=exact_iterate_landing_preimages hd (globalChart d hd) hc hvA n hReg hAv
  obtain ⟨eB,heB⟩:=exact_iterate_landing_preimages hd (globalChart d hd) hc hvB n hReg hBv
  let α:X→ℂ:=fun x=>(eA.symm ⟨x.1,x.2.2⟩:ℂ)
  let β:X→ℂ:=fun x=>(eB.symm ⟨x.1,x.2.2⟩:ℂ)
  have hαP (x:X):(α x)^(d^n)=vA:=(eA.symm ⟨x.1,x.2.2⟩).2
  have hβP (x:X):(β x)^(d^n)=vB:=(eB.symm ⟨x.1,x.2.2⟩).2
  have normRoot {u v:ℂ} (hv:‖v‖=1) (h:u^(d^n)=v):‖u‖=1 := by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num: (0:ℝ)≤1) (pow_ne_zero n (by omega:d≠0))).mp
    rw [←norm_pow,h,hv,one_pow]
  have hαN(x:X):‖α x‖=1:=normRoot hvA (hαP x)
  have hβN(x:X):‖β x‖=1:=normRoot hvB (hβP x)
  have hαL(x:X):Tendsto (rayPt (χ d hd) c (α x)) (𝓝[>] 0) (𝓝 x.1):=by
    simpa [α] using heA (eA.symm ⟨x.1,x.2.2⟩)
  have hβL(x:X):Tendsto (rayPt (χ d hd) c (β x)) (𝓝[>] 0) (𝓝 x.1):=by
    simpa [β] using heB (eB.symm ⟨x.1,x.2.2⟩)
  have hNe:vA≠vB:=by
    dsimp [vA,vB]
    have hphase (a:ℝ):stripExp (0,a)=phaseAngle a := by
      unfold stripExp stripComplex phaseAngle
      congr 1
      apply Complex.ext <;> simp
    rw [hphase,hphase]
    exact phaseAngle_ne_of_strict_turn hAB hB1
  have hVJ:TauCeti.IsJordanDomain V:=actual_truncated_sector_jordan_domain hd hc hH hAB hB1 hA hB
  have hWsub:W⊆F⁻¹' V:=connectedComponentIn_subset _ _
  have hVfr:frontier V=capJordan hd c A B H q:=actual_truncated_sector_frontier_eq hd hc hH hAB hB1 hA hB
  have hqFr:q∈frontier V:=by
    have e:=target_ray_segment hd hc hH hAB hB1 hA hB (v:=vA) (Or.inl rfl) (t:=0) ⟨le_rfl,hH.le⟩
    simpa [extendLanding] using e
  have hRaySub (v:ℂ) (hv:v=vA∨v=vB) :
      Disjoint V (closedRay (χ d hd) c v q) := by
    rcases hv with rfl|rfl
    · change Disjoint V (closedRay (χ d hd) c (stripExp (0,A)) q)
      rw [←completed_closedRay_eq]
      exact disjoint_left.2 fun z hz hzG=>connectedComponentIn_subset _ _ hz.1 (Or.inl hzG)
    · change Disjoint V (closedRay (χ d hd) c (stripExp (0,B)) q)
      rw [←completed_closedRay_eq]
      exact disjoint_left.2 fun z hz hzG=>connectedComponentIn_subset _ _ hz.1 (Or.inr hzG)
  have hDisj (x:X) {u v:ℂ} (hu:‖u‖=1) (huv:u^(d^n)=v) (hv:v=vA∨v=vB) :
    Disjoint W (closedRay (χ d hd) c u x.1) := by
    refine disjoint_left.2 ?_
    intro z hz hw
    have hzF:F z∈V:=hWsub hz
    apply disjoint_left.1 (hRaySub v hv) hzF
    rcases hw with hz'|⟨t,ht,rfl⟩
    · exact Or.inl (by change F z=q;rw [show z=x.1 from hz',x.2.2])
    · right
      refine ⟨D*t,mul_pos hD ht,?_⟩
      rw [←huv]
      exact (map_iterate_ray hd (globalChart d hd) hc hu ht n).symm
  refine ⟨α,β,fun x=>⟨hαN x,hβN x,fun h=>hNe ((hαP x).symm.trans ((congrArg (fun z:ℂ=>z^(d^n)) h).trans (hβP x))),
    hαP x,hβP x,hαL x,hβL x⟩,?_,?_⟩
  · intro x
    exact disjoint_union_right.2 ⟨hDisj x (hαN x) (hαP x) (Or.inl rfl),
      hDisj x (hβN x) (hβP x) (Or.inr rfl)⟩
  intro z hz
  have hzV:F z∈frontier V:=actual_component_frontier_maps hd c hVJ.isOpen hz
  have hFr := hzV
  rw [hVfr,capJordan_eq_three_arcs hd c (q:=q) hH hAB] at hFr
  have hzHeight:greenPotential d c (F z)=D*greenPotential d c z:=greenPotential_iterate d hd c z n
  have hBound {s:ℝ} (hs:greenPotential d c (F z)=s) (h:H≤s) :
      H/D≤greenPotential d c z := (div_le_iff₀ hD).2 (by rw [mul_comm,←hzHeight,hs];exact h)
  have hOnRay
      {θ:ℝ} (hv:stripExp (0,θ)=vA∨stripExp (0,θ)=vB)
      (hθ:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 q))
      {s:ℝ} (hs:s∈Icc 0 H) (hsF:completedRay hd c θ q s=F z) :
      z∈⋃ x:X,closedRay (χ d hd) c (α x) x.1∪closedRay (χ d hd) c (β x) x.1 := by
    rcases hs.1.eq_or_lt with hs0|hs0
    · subst s
      have hzq:F z=q:=by simpa [completedRay,extendLanding] using hsF.symm
      let x:X:=⟨z,hz.1,hzq⟩
      exact mem_iUnion.2 ⟨x,Or.inl (Or.inl rfl)⟩
    have hG:greenPotential d c (F z)=s:=hsF ▸ completedRay_green hd hc hθ s hs.1
    have hzPos:0<greenPotential d c z:=by
      rw [hzHeight] at hG
      exact pos_of_mul_pos_left (by rw [mul_comm,hG];exact hs0) hD.le
    obtain ⟨p,hp,hpG,hpz⟩:=physicalStrip_onto hd hc hzPos
    let u:=stripExp (0,p.2)
    have hu:‖u‖=1:=by simp [u,stripExp_norm]
    have hzRay:rayPt (χ d hd) c u p.1=z:=by
      change rayPt (χ d hd) c (stripExp (0,p.2)) p.1=z
      rw [←physicalStrip_as_ray]
      exact hpz
    have hvPhase:u^(d^n)=stripExp (0,θ):=by
      have e:=map_iterate_ray hd (globalChart d hd) hc hu hp n
      rw [hzRay] at e
      have hS:s=D*p.1:=by rw [hpG,←hzHeight,hG]
      have e':rayPt (χ d hd) c (stripExp (0,θ)) s=F z:=by
        simpa [completedRay,extendLanding,hs0,physicalStrip_as_ray] using hsF
      have he:rayPt (χ d hd) c (u^(d^n)) s=rayPt (χ d hd) c (stripExp (0,θ)) s := by
        rw [hS] at e' ⊢
        exact e.symm.trans e'.symm
      have hφ:=congrArg (globalPhi d hd c) he
      rw [ray_phi hd (globalChart d hd) hc (by simp [norm_pow,hu]) hs0,
        ray_phi hd (globalChart d hd) hc (by simp [stripExp_norm]) hs0] at hφ
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hφ
    have hTH:D*p.1≤H:=by rw [hpG,←hzHeight,hG];exact hs.2
    have hCapture {v:ℂ} (hv':v=vA∨v=vB)
        {x:ℂ} (hx:F x=q)
        (huv:u^(d^n)=v)
        (hland:Tendsto (rayPt (χ d hd) c u) (𝓝[>] 0) (𝓝 x)) :
        x∈closure W := by
      have hMeet:((extendLanding (rayPt (χ d hd) c u) x '' Icc 0 p.1)∩closure W).Nonempty:=
        ⟨z,⟨p.1,⟨hp.le,le_rfl⟩,by simpa [extendLanding,hp] using hzRay⟩,hz.1⟩
      have he:=capture_completed_ray_lift hd hc hH hAB hB1 hA hB hReg
        hu huv hv' hx hland hp.le hTH hMeet
      exact he ⟨0,⟨le_rfl,hp.le⟩,by simp [extendLanding]⟩
    rcases hv with hv|hv
    · have hP:u^(d^n)=vA:=hvPhase.trans hv
      let uA:{w:ℂ//w^(d^n)=vA}:=⟨u,hP⟩
      let x:=eA uA
      have hxC:x.1∈closure W:=hCapture (Or.inl rfl) x.2 hP (heA uA)
      let x':X:=⟨x.1,hxC,x.2⟩
      have he:α x'=u:=by simp [α,x',x,uA]
      exact mem_iUnion.2 ⟨x',Or.inl (Or.inr ⟨p.1,hp,he.symm ▸ hzRay⟩)⟩
    · have hP:u^(d^n)=vB:=hvPhase.trans hv
      let uB:{w:ℂ//w^(d^n)=vB}:=⟨u,hP⟩
      let x:=eB uB
      have hxC:x.1∈closure W:=hCapture (Or.inr rfl) x.2 hP (heB uB)
      let x':X:=⟨x.1,hxC,x.2⟩
      have he:β x'=u:=by simp [β,x',x,uB]
      exact mem_iUnion.2 ⟨x',Or.inr (Or.inr ⟨p.1,hp,he.symm ▸ hzRay⟩)⟩
  rcases hFr with (⟨s,hs,he⟩|⟨⟨t,θ⟩,⟨ht,hθ⟩,he⟩)|⟨s,hs,he⟩
  · exact Or.inr (hOnRay (Or.inl rfl) hA hs he)
  · change t=H at ht
    subst t
    exact Or.inl (hBound (by rw [←he,physicalStrip_green hd hc (q:=(H,θ)) hH]) le_rfl)
  · exact Or.inr (hOnRay (Or.inr rfl) hB hs he)

end GeneralMultibrot.ActualRawBoundaryPairs
