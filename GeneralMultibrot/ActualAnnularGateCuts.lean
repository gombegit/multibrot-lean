/-
Private general-degree Multibrot. One actual standard annular radial
cut per physical old gate, selected with a genuine accessible inner
landing and upper landing in the exact gate's open cap. All cuts are
distinct modulo the complete annular deck group.
-/
module
public import GeneralMultibrot.ActualJordanAnnularUpperEnd
public import GeneralMultibrot.ActualGlobalGateCapIncidence
public import GeneralMultibrot.CanonicalAF
public import GeneralMultibrot.CanonicalAccessiblePointAvoidance

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.BoundedUniversalCoverCore GeneralMultibrot.AnnularCollarCover GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanAnnularUpperEnd GeneralMultibrot.ActualJordanAnnularOuterLift
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualShiftedRayModel
open GeneralMultibrot.ActualGlobalGateCapIncidence GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ExteriorCovering
noncomputable section
namespace GeneralMultibrot.ActualAnnularGateCuts
set_option maxHeartbeats 2000000

/-- Horizontal lower-end chart from the genuinely complete vertical
annular cover, preserving the exact end filter and deck fibers. -/
theorem actual_annular_as_lower_AF {Y K:Set ℂ} {R:ℂ→ℂ} {h:ℝ}
    (hYo:IsOpen Y) (A:AnnularStripCover h Y R)
    (hs:∀y∈Y,∃z∈verticalStrip h,R z=y)
    (hf:∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I)
    (hlow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O):
    AF Y (𝓝ˢ K) (fun z=>R (-I*z)) h := by
  let P:ℂ→ℂ:=fun z=>R (-I*z)
  have D:DCov (verticalStrip h) R Y:=DCov.of_cov (strip_open h) A.holo A.maps A.cover
  have D':DCov (S h) (fun z=>-I*z) (verticalStrip h):=DCov.of_inv (isOpen_S h) (by fun_prop) (by fun_prop)
    rotate_to_vertical rotate_to_horizontal (fun z _=>by linear_combination -z*I_sq) (fun z _=>by linear_combination -z*I_sq)
  have C:DCov (S h) P Y:=D.comp (strip_open h) (isOpen_S h) D'
  have hCov:=C.isCov (isOpen_S h) hYo
  have hS:Surjective C.maps.restrict:=by
    intro y
    obtain ⟨w,hw,he⟩:=hs _ y.2
    refine ⟨⟨I*w,rotate_to_horizontal hw⟩,Subtype.ext ?_⟩
    change R (-I*(I*w))=y.1
    rw [show -I*(I*w)=w by linear_combination -w*I_sq,he]
  have hPper:∀z∈S h,P (z+1)=P z:=by
    intro z hz
    change R (-I*(z+1))=R (-I*z)
    rw [show -I*(z+1)=(-I*z)+(-1:ℤ)*I by push_cast;ring]
    exact strip_period_int A.period (rotate_to_vertical hz) (-1)
  have hPlo:∀O∈𝓝ˢ K,∃ε>0,∀z∈S h,z.im<ε→P z∈O:=by
    intro O hO
    obtain ⟨ε,hε,hL⟩:=hlow O hO
    exact ⟨ε,hε,fun z hz h=>hL _ (rotate_to_vertical hz) (by simpa using h)⟩
  have hPf:∃ε>0,∀z∈S h,∀w∈S h,z.im<ε→w.im<ε→P z=P w→∃n:ℤ,w=z+n:=by
    refine ⟨h,A.pos,?_⟩
    intro z hz w hw _ _ he
    obtain ⟨n,hn⟩:=hf _ (rotate_to_vertical hz) _ (rotate_to_vertical hw) he
    refine ⟨-n,?_⟩
    push_cast
    linear_combination I*hn+(w-z+(n:ℂ))*I_sq
  exact af_of_actual_cover A.pos C.diff C.der C.maps hCov hS hPper hPlo hPf

/-- The cap of one true gate is relatively open in the actual old
Jordan cell frontier. A sufficiently narrow physical angular
rectangle meets the frontier only on this cap. -/
theorem actual_gate_cap_phase_relatively_open {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖)
    {Q:ℝ→ℂ} (hQ:Continuous Q) (hQfr:∀s,Q s∈frontier (cell d hd c X H a))
    (g:↥(gatePairs hd c X (cell d hd c X H a) H)) :
    IsOpen {s:ℝ|Q s∈physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2)} := by
  let Ω:=cell d hd c X H a
  let C:=physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2)
  let W:=physicalStrip hd c '' (Ioo (H/2) (2*H)×ˢIoo g.1.1 g.1.2)
  have hW:IsOpen W:=physicalStrip_open_image hd hc (isOpen_Ioo.prod isOpen_Ioo) (fun _ h=>(half_pos hH).trans h.1.1)
  have hF:frontier Ω⊆truncatedCuts d hd c X H:=by
    simpa only [compl_compl,Ω,cell] using TauCeti.frontier_connectedComponentIn_subset_compl
      (truncatedCuts_closed_connected hd hc hX hOld hH).1.isOpen_compl a
  have hCl:closure Ω⊆{z:ℂ|greenPotential d c z≤H}:=closure_minimal
    (fun z hz=>by
      change greenPotential d c z≤H
      exact le_of_lt (lt_of_not_ge (fun he=>connectedComponentIn_subset _ _ hz (Or.inr he))))
    (isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hCW:C⊆W:=by
    rintro z ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩
    change t=H at ht
    subst t
    exact ⟨(H,θ),⟨⟨half_lt_self hH,by linarith⟩,hθ⟩,rfl⟩
  have hWC:W∩frontier Ω⊆C:=by
    rintro z ⟨⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩,hz⟩
    have ht0:0<t:=(half_pos hH).trans ht.1
    have he:=hF hz
    have htG:t=H:=by
      have hle:=hCl (frontier_subset_closure hz)
      change greenPotential d c (physicalStrip hd c (t,θ))≤H at hle
      rw [physicalStrip_green hd hc ht0] at hle
      rcases he with he|he
      · exact False.elim (g.2.2.1.2.2.2.2 θ ((actual_old_cut_phase_iff hd hc ht0).1 he) hθ)
      · change H≤greenPotential d c (physicalStrip hd c (t,θ)) at he
        rw [physicalStrip_green hd hc ht0] at he
        exact le_antisymm hle he
    exact ⟨(t,θ),⟨htG,hθ⟩,rfl⟩
  have hEq:{s:ℝ|Q s∈C}=Q ⁻¹' W:=by
    ext s
    exact ⟨fun hs=>hCW hs,fun hs=>hWC ⟨hs,hQfr s⟩⟩
  change IsOpen {s:ℝ|Q s∈C}
  rw [hEq]
  exact hW.preimage hQ

/-- Each true gate has a genuine standard radial annular crosscut
whose lower physical limit avoids any prescribed finite set of
physical marks and lies on the actual compact inner flower, whose
upper limit is in the gate's open physical cap. -/
theorem actual_gate_safe_radial_cut {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖)
    {K:Set ℂ} (hK:IsCompact K) {R:ℂ→ℂ} {h:ℝ}
    (A:AnnularStripCover h (cell d hd c X H a\K) R)
    (hs:∀y∈cell d hd c X H a\K,∃z∈verticalStrip h,R z=y)
    (hf:∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I)
    (hLow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O)
    {Q:ℝ→ℂ} (hQ:Continuous Q) (hQfr:∀s,Q s∈frontier (cell d hd c X H a))
    (hQs:∀z∈frontier (cell d hd c X H a),∃s:ℝ,Q s=z)
    (hQU:∀s:ℝ,Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)) (𝓝 (Q s)))
    {Bad:Set ℂ} (hBad:Bad.Finite)
    (g:↥(gatePairs hd c X (cell d hd c X H a) H)) :
    ∃s:ℝ, Q s∈physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2)∧
      ∃l∈K\Bad,Tendsto (fun t:ℝ=>R ((t:ℂ)+(s:ℂ)*I)) (𝓝[>] 0) (𝓝 l) := by
  let U:=cell d hd c X H a
  let Y:=U\K
  let C:=physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2)
  have hUo:IsOpen U:=(truncatedCuts_closed_connected hd hc hX hOld hH).1.isOpen_compl.connectedComponentIn
  have hUb:IsBounded U:=by
    have hsub:U⊆{z|greenPotential d c z∈Icc 0 H}:=fun z hz=>⟨greenPotential_nonneg d hd c z,
      le_of_lt (lt_of_not_ge (fun he=>connectedComponentIn_subset _ _ hz (Or.inr he)))⟩
    exact (isCompact_greenSet hd c (I:=Icc 0 H) isCompact_Icc).isBounded.subset hsub
  have hYb:IsBounded Y:=hUb.subset sdiff_subset
  have hAF:=actual_annular_as_lower_AF (hUo.sdiff hK.isClosed) A hs hf hLow
  let θ:ℝ:=(g.1.1+g.1.2)/2
  have hθ:θ∈Ioo g.1.1 g.1.2:=by dsimp [θ];constructor <;> linarith [g.2.2.1.2.2.1]
  let z:=physicalStrip hd c (H,θ)
  have hzC:z∈C:=⟨(H,θ),⟨rfl,hθ⟩,rfl⟩
  have hzF:z∈frontier U:=actual_closed_gate_cap_in_frontier hd hc hX hOld hH g
    ⟨(H,θ),⟨rfl,hθ.1.le,hθ.2.le⟩,rfl⟩
  obtain ⟨s,hsQ⟩:=hQs z hzF
  have hsC:Q s∈C:=hsQ.symm ▸ hzC
  have hOpen:=actual_gate_cap_phase_relatively_open hd hc hH hX hOld hQ hQfr g
  obtain ⟨δ,hδ,hBall⟩:=Metric.isOpen_iff.mp hOpen s hsC
  let ε:=min (δ/2) (1/4)
  have hε:0<ε:=lt_min (half_pos hδ) (by norm_num)
  obtain ⟨v,hv,l,hlBad,hLand⟩:=actual_accessible_avoid_physical_points hAF hYb
    (a:= -s-ε) (b:= -s+ε) (by linarith) (by have h:=min_le_right (δ/2) (1/4:ℝ);linarith) hBad
  have hvQ:Q (-v)∈C:=hBall (by rw [mem_ball,Real.dist_eq,abs_lt];dsimp [ε] at hv ⊢;constructor <;> linarith [hv.1,hv.2,min_le_left (δ/2) (1/4:ℝ)])
  have hL:Tendsto (fun t:ℝ=>R ((t:ℂ)+((-v:ℝ):ℂ)*I)) (𝓝[>] 0) (𝓝 l):=by
    apply hLand.congr'
    filter_upwards with t
    congr 1
    push_cast
    linear_combination -t*I_sq
  have hLK:l∈K:=by
    by_contra hn
    have hdisj:Disjoint (𝓝ˢ K) (𝓝 l):=by
      have he:Disjoint K {l}:=disjoint_singleton_right.2 hn
      have h:=(SeparatedNhds.of_isCompact_isCompact hK isCompact_singleton he).disjoint_nhdsSet
      rwa [nhdsSet_singleton] at h
    obtain ⟨O,hO,V,hV,hDV⟩:=Filter.disjoint_iff.mp hdisj
    obtain ⟨η,hη,hR⟩:=hLow O hO
    have hEventually:∀ᶠ t:ℝ in 𝓝[>] 0,R ((t:ℂ)+((-v:ℝ):ℂ)*I)∈O:=by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hη A.pos)] with t ht
      exact hR _ (by simp [verticalStrip,ht.1,ht.2.trans_le (min_le_right _ _)]) (by simpa using ht.2.trans_le (min_le_left _ _))
    obtain ⟨t,htO,htV⟩:=(hEventually.and (hL.eventually hV)).exists
    exact disjoint_left.1 hDV htO htV
  exact ⟨-v,hvQ,l,⟨hLK,hlBad⟩,hL⟩

end GeneralMultibrot.ActualAnnularGateCuts
