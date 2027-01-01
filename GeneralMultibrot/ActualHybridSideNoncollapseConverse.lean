/-
Private general-degree Multibrot. Converse to physical two-sided
phase separation: two DISTINCT intrinsic phase limits of actual
global co-landing rays force genuine old little-fill material on both
physical sides. An empty side has preconnected local approach, carried
through the true open hybrid chart; its model circular attachment is
a singleton by the verified conformal area/short-crosscut argument.
No next child, boundary extension, or global local connectivity.
-/
module
public import GeneralMultibrot.ActualCanonicalExteriorPair
public import GeneralMultibrot.CanonicalAccessZeroSide
public import GeneralMultibrot.ActualSectorJordanApproach
public import GeneralMultibrot.ActualFixedSectorComplements

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualCharacteristicPath GeneralMultibrot.ActualRawSectorTarget
noncomputable section
namespace GeneralMultibrot.ActualHybridSideNoncollapseConverse
set_option maxHeartbeats 2200000

/-- An actual physical side free of old little-fill material has only
one intrinsic unit-circle phase at its cusp. -/
theorem actual_empty_physical_side_same_intrinsic_phase {d:ℕ} (hd:2≤d)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b))
    (hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b))
    {K V:Set ℂ} (hK:IsCompact K) (hb:b∈K) (hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V) (hKV:K⊆V) {J:ℂ→ℂ}
    (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    (hEmpty:Disjoint K (gapSector hd c b A B))
    {u v:ℂ} (hu:‖u‖=1) (hv:‖v‖=1)
    (hA:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 u))
    (hB:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 v)) :
    u=v := by
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=gapSector hd c b A B
  let M:=filledJuliaSet d a
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hP:=actual_sector_isPreconnectedApproachAt hd hc hAB hB1 hAL hBL
  have hUB:=CutTopology.closure_comp hLine.1 (physicalStrip hd c (1,(A+B)/2))
  have hMat:∀ z∈closure U,z∈K→z=b:=by
    intro z hz hzK
    rcases hUB hz with h|h
    · exact (disjoint_left.1 hEmpty hzK h).elim
    · have e:z∈({b}:Set ℂ):=hLine.2 ▸ (show z∈filledJuliaSet d c∩G from ⟨hKG hzK,h⟩)
      exact e
  obtain ⟨R,hR,hRV⟩:=Metric.mem_nhds_iff.mp (hVo.mem_nhds (hKV hb))
  let r:=R/2
  have hr:0<r:=half_pos hR
  have hrV:closedBall b r⊆V:=(closedBall_subset_ball (half_lt_self hR)).trans hRV
  let C:=U∩ball b r
  let D:=J '' C
  have hCV:closure C⊆V:=
    (closure_mono inter_subset_right).trans (closure_ball_subset_closedBall.trans hrV)
  have hClComp:IsCompact (closure C):=
    (isCompact_closedBall b r).of_isClosed_subset isClosed_closure
      ((closure_mono inter_subset_right).trans closure_ball_subset_closedBall)
  have hClImage:IsCompact (J '' closure C):=hClComp.image_of_continuousOn (hJc.mono hCV)
  have hDCl:closure D⊆J '' closure C:=
    closure_minimal (image_mono subset_closure) hClImage.isClosed
  have hDb:IsBounded D:=hClImage.isBounded.subset (image_mono subset_closure)
  have hBCl (z:ℂ) (hz:z∈closure U) (hzr:z∈ball b r):z∈closure C:=by
    apply _root_.mem_closure_iff.mpr
    intro W hWo hzW
    obtain ⟨w,hwWr,hwU⟩:=_root_.mem_closure_iff.mp hz (W∩ball b r) (hWo.inter isOpen_ball) ⟨hzW,hzr⟩
    exact ⟨w,hwWr.1,⟨hwU,hwWr.2⟩⟩
  have hbU:b∈closure U:=
    closure_mono inter_subset_left (actual_raw_sector_boundary_closure hd hc hAB hB1 one_pos hAL hBL).1
  have hbC:b∈closure C:=hBCl b hbU (mem_ball_self hr)
  have hJbC:ContinuousAt J b:=hJc.continuousAt (hVo.mem_nhds (hKV hb))
  have hbD:J b∈closure D:=mem_closure_image hJbC hbC
  have hbM:J b∈M:=by change J b∈filledJuliaSet d a;rw [←hImg];exact mem_image_of_mem J hb
  have hJK {z:ℂ} (hzV:z∈V) (hzK:z∉K):J z∉M:=by
    intro hz
    change J z∈filledJuliaSet d a at hz
    rw [←hImg] at hz
    obtain ⟨w,hw,he⟩:=hz
    exact hzK (hJi (hKV hw) hzV he ▸ hw)
  have hCK:C⊆Kᶜ:=fun z hz he=>disjoint_left.1 hEmpty he hz.1
  have hCV':C⊆V:=subset_closure.trans hCV
  have hDm:D⊆Mᶜ:=by
    rintro _ ⟨z,hz,rfl⟩
    exact hJK (hCV' hz) (hCK hz)
  have hContact:∀ z∈closure D,z∈M→z=J b:=by
    intro z hz hzM
    obtain ⟨w,hw,rfl⟩:=hDCl hz
    change J w∈filledJuliaSet d a at hzM
    rw [←hImg] at hzM
    obtain ⟨x,hx,he⟩:=hzM
    have hxw:=hJi (hKV hx) (hCV hw) he
    have hwK:w∈K:=hxw ▸ hx
    rw [hMat w (closure_mono inter_subset_left hw) hwK]
  have hApproach:TauCeti.IsPreconnectedApproachAt D (J b):=by
    rw [TauCeti.isPreconnectedApproachAt_def]
    intro s hs
    have hS:J ⁻¹' s∩ball b r∈𝓝 b:=inter_mem (hJbC.preimage_mem_nhds hs) (ball_mem_nhds b hr)
    obtain ⟨W,hW,hWsub,hWC⟩:=(TauCeti.isPreconnectedApproachAt_def.mp hP) _ hS
    have hWV:W⊆V:=fun z hz=>hrV (ball_subset_closedBall (hWsub hz).2)
    have hJW:J '' W∈𝓝 (J b):=by
      obtain ⟨O,hOW,hOo,hbO⟩:=_root_.mem_nhds_iff.1 hW
      exact Filter.mem_of_superset ((hOpen O hOo (hOW.trans hWV)).mem_nhds (mem_image_of_mem J hbO)) (image_mono hOW)
    have hJWs:J '' W⊆s:=by rintro _ ⟨z,hz,rfl⟩;exact (hWsub hz).1
    refine ⟨J '' W,hJW,hJWs,?_⟩
    have he:D∩(J '' W)=J '' (U∩W):=by
      ext z
      constructor
      · rintro ⟨⟨x,hx,he⟩,⟨y,hy,hyz⟩⟩
        have hxy:x=y:=hJi (hCV' hx) (hWV hy) (he.trans hyz.symm)
        exact ⟨x,⟨hx.1,hxy.symm ▸ hy⟩,he⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,⟨hx.1,(hWsub hx.2).2⟩,rfl⟩,mem_image_of_mem J hx.2⟩
    rw [he]
    exact hWC.image _ (hJc.mono (inter_subset_right.trans hWV))
  let E:=actual_global_exterior_pair hd ha
  obtain ⟨w,hw,_,hCircle⟩:=actual_bounded_sector_one_circular_attachment E (isCompact_filledJuliaSet hd a)
    hbM hDb hDm hbD hContact hApproach
  have hRaw:=actual_raw_sector_boundary_closure hd hc hAB hB1 one_pos hAL hBL
  have hSide (θ:ℝ) (hθ:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 b))
      (hθCl:∀t∈Ioo (0:ℝ) 1,physicalStrip hd c (t,θ)∈closure (sectorBelow hd c A B 1 b))
      {p:ℂ} (hp:‖p‖=1)
      (hPL:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,θ)))) (𝓝[>] 0) (𝓝 p)) : p=w:=by
    have hSmall:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 1:=Ioo_mem_nhdsGT one_pos
    have hBall:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),physicalStrip hd c (t,θ)∈ball b r:=
      hθ.eventually (ball_mem_nhds b hr)
    have hEv:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),
        globalPhi d hd a (J (physicalStrip hd c (t,θ)))∈closure (globalPhi d hd a '' D):=by
      filter_upwards [hSmall,hBall] with t ht htB
      let z:=physicalStrip hd c (t,θ)
      have hzU:z∈closure U:=closure_mono inter_subset_left (hθCl t ht)
      have hzC:z∈closure C:=hBCl z hzU htB
      have hzV:z∈V:=hCV hzC
      have hzJ:J z∈closure D:=mem_closure_image (hJc.continuousAt (hVo.mem_nhds hzV)) hzC
      have hzK:z∉K:=by
        intro hzK
        have e:=greenPotential_zero_of_mem_filled hd (hKG hzK)
        change greenPotential d c (physicalStrip hd c (t,θ))=0 at e
        rw [physicalStrip_green hd hc ht.1] at e
        exact ht.1.ne' e
      have hzM:J z∈Mᶜ:=hJK hzV hzK
      have hPhi:ContinuousAt (globalPhi d hd a) (J z):=
        E.theta_diff.continuousOn.continuousAt ((isClosed_filledJuliaSet hd a).isOpen_compl.mem_nhds hzM)
      exact mem_closure_image hPhi hzJ
    have hpCl:p∈closure (globalPhi d hd a '' D):=isClosed_closure.mem_of_tendsto hPL hEv
    exact hCircle p hpCl hp
  exact (hSide A hAL hRaw.2.1 hu hA).trans (hSide B hBL hRaw.2.2 hv hB).symm

/-- The distinct intrinsic endpoint limits explicitly force nonempty
actual old filled material on both physical global-ray pair sides. -/
theorem actual_distinct_intrinsic_phases_two_sides {d:ℕ} (hd:2≤d)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b))
    (hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b))
    {K V:Set ℂ} (hK:IsCompact K) (hb:b∈K) (hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V) (hKV:K⊆V) {J:ℂ→ℂ}
    (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    {u v:ℂ} (hu:‖u‖=1) (hv:‖v‖=1) (hNe:u≠v)
    (hA:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 u))
    (hB:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 v)) :
    let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
    (K∩connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))).Nonempty ∧
    (K∩connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))).Nonempty := by
  have hU:(K∩gapSector hd c b A B).Nonempty:=by
    by_contra h
    have he:Disjoint K (gapSector hd c b A B):=disjoint_left.2 (fun x hx hy=>h ⟨x,⟨hx,hy⟩⟩)
    exact hNe (actual_empty_physical_side_same_intrinsic_phase hd hc ha hAB hB1 hAL hBL
      hK hb hKG hVo hKV hJc hJi hOpen hImg he hu hv hA hB)
  have hTurn(t:ℝ):physicalStrip hd c (t,A+1)=physicalStrip hd c (t,A):=by
    simpa only [Int.cast_one] using physical_turn hd c t A (1:ℤ)
  have hA1L:Tendsto (fun t=>physicalStrip hd c (t,A+1)) (𝓝[>] 0) (𝓝 b):=by
    simpa only [hTurn] using hAL
  have hA1:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A+1)))) (𝓝[>] 0) (𝓝 u):=by
    simpa only [hTurn] using hA
  have hW:(K∩gapSector hd c b B (A+1)).Nonempty:=by
    by_contra h
    have he:Disjoint K (gapSector hd c b B (A+1)):=disjoint_left.2 (fun x hx hy=>h ⟨x,⟨hx,hy⟩⟩)
    exact hNe.symm (actual_empty_physical_side_same_intrinsic_phase hd hc ha hB1 (by linarith)
      hBL hA1L hK hb hKG hVo hKV hJc hJi hOpen hImg he hv hu hB hA1)
  exact ⟨hU,(opposite_sector_eq hd c b A B) ▸ hW⟩

end GeneralMultibrot.ActualHybridSideNoncollapseConverse
