/-
Inverse-lift of an actual angular sector avoiding the critical value.
A global analytic d-th root on the true sector has a fixed integer
angle residue on its full exterior strip. Boundary limits then reduce
to the connected cluster set at the common landing.
-/
module
public import GeneralMultibrot.ActualShortestPortraitSector
public import GeneralMultibrot.ActualDynamicalRaySectors
public import GeneralMultibrot.TauCeti.Topology.ClusterSet
public import GeneralMultibrot.BoundedLocalBranches
public import GeneralMultibrot.PrimitiveMarkedContacts

@[expose] public section
open Set Function Filter Topology Metric Complex
open scoped Real
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PowerCovering GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RationalRayLanding GeneralMultibrot.RayPullbackLanding

namespace GeneralMultibrot.ActualShortestSectorInverse
set_option maxHeartbeats 1500000

/-- The actual exterior angle of an inverse branch on a connected angular
strip has one integer residue, independent of height or angle. -/
theorem inverse_sheet_angle_on_strip {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {A B : ℝ} (hAB : A<B)
    {S : Set ℂ} {g : ℂ→ℂ} (hg : ContinuousOn g S)
    (hInv : ∀ z∈S,criticalIter d c (g z)=z)
    (hStrip : ∀ t>0,∀ θ∈Ioo A B,physicalStrip hd c (t,θ)∈S) :
    ∃ j : ℤ,∀ t>0,∀ θ∈Ioo A B,
      g (physicalStrip hd c (t,θ))=physicalStrip hd c (t/d,(θ+j)/d) := by
  let U : Set (ℝ×ℝ) := Ioi 0 ×ˢ Ioo A B
  let Z := physicalStrip hd c
  let L : ℝ×ℝ→ℂ := g ∘ Z
  let W : ℝ×ℝ→ℂ := fun v=>stripExp (v.1/d,v.2/d)
  let Q : ℝ×ℝ→ℂ := fun v=>globalPhi d hd c (L v)/W v
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hUmap : MapsTo Z U S := fun v hv=>hStrip v.1 hv.1 v.2 hv.2
  have hZ : ContinuousOn Z U := (continuousOn_physicalStrip hd hc).mono (fun _ h=>h.1)
  have hL : ContinuousOn L U := hg.comp hZ hUmap
  have hLgreen (v : ℝ×ℝ) (hv : v∈U) : greenPotential d c (L v)=v.1/d := by
    have he := greenPotential_step d hd c (L v)
    have hI : criticalIter d c (L v)=Z v := hInv _ (hUmap hv)
    rw [hI] at he
    change greenPotential d c (physicalStrip hd c v)=_ at he
    rw [physicalStrip_green hd hc hv.1] at he
    apply (eq_div_iff hd0.ne').2
    linarith [he]
  have hLD (v : ℝ×ℝ) (hv : v∈U) : (c,L v)∈dynamicalDomain d := by
    change greenPotential d c 0<greenPotential d c (L v)
    rw [greenPotential_zero_of_mem hd hc,hLgreen v hv]
    exact div_pos hv.1 hd0
  have hPC : ContinuousOn (fun v=>globalPhi d hd c (L v)) U :=
    (globalChart d hd).phi_cont.comp (continuousOn_const.prodMk hL) (fun v hv=>hLD v hv)
  have hW : Continuous W := continuous_stripExp.comp (by fun_prop)
  have hWne (v : ℝ×ℝ) : W v≠0 := exp_ne_zero _
  have hQc : ContinuousOn Q U := hPC.div hW.continuousOn (fun v _=>hWne v)
  have hPow (v : ℝ×ℝ) (hv : v∈U) : (Q v)^d=1 := by
    have h := (globalChart d hd).conjugacy (c,L v) (hLD v hv)
    change globalPhi d hd c (criticalIter d c (L v))=globalPhi d hd c (L v)^d at h
    have hI : criticalIter d c (L v)=Z v := hInv _ (hUmap hv)
    rw [hI] at h
    change globalPhi d hd c (physicalStrip hd c v)=_ at h
    rw [physicalStrip_phi hd hc hv.1] at h
    have hWpow : (W v)^d=stripExp v := by
      dsimp [W]
      rw [stripExp_pow]
      congr 1
      apply Prod.ext <;> field_simp
    dsimp [Q]
    rw [div_pow,← h,hWpow]
    exact div_self (exp_ne_zero _)
  let v₀ : ℝ×ℝ := (1,(A+B)/2)
  have hv₀ : v₀∈U := ⟨one_pos,by change A<(A+B)/2 ∧ (A+B)/2<B; constructor <;> linarith⟩
  have hConst (v : ℝ×ℝ) (hv : v∈U) : Q v=Q v₀ :=
    (isPreconnected_Ioi.prod isPreconnected_Ioo).constant_of_mapsTo
      (powerFiber_finite d (by omega) 1 one_ne_zero).isDiscrete hQc
      (fun v hv=>hPow v hv) hv hv₀
  have hQnorm : ‖Q v₀‖=1 := Complex.norm_eq_one_of_pow_eq_one (hPow v₀ hv₀) (by omega)
  obtain ⟨a,ha⟩ := exists_real_angle hQnorm
  have hPa : phaseAngle ((d:ℝ)*a)=phaseAngle 0 := by rw [phaseAngle_pow,ha,hPow v₀ hv₀,phaseAngle];simp
  obtain ⟨j,hj⟩ := phaseAngle_eq_iff.1 hPa
  have hja : a=(j:ℝ)/d := by apply (eq_div_iff hd0.ne').2; linarith
  refine ⟨j,?_⟩
  intro t ht θ hθ
  let v : ℝ×ℝ := (t,θ)
  have hv : v∈U := ⟨ht,hθ⟩
  have he := hConst v hv
  change globalPhi d hd c (L v)/W v=Q v₀ at he
  rw [← ha,hja] at he
  have he' := (div_eq_iff (hWne v)).1 he
  have hφ : globalPhi d hd c (L v)=stripExp (t/d,(θ+j)/d) := by
    rw [he']
    dsimp [W,v]
    unfold phaseAngle stripExp
    rw [← exp_add]
    congr 1
    apply Complex.ext <;> simp [stripComplex] <;> ring
  have hBack := (globalChart d hd).chi_phi (c,L v) (hLD v hv)
  change globalChi d hd c (globalPhi d hd c (L v))=L v at hBack
  rw [hφ] at hBack
  exact hBack.symm

end GeneralMultibrot.ActualShortestSectorInverse

namespace GeneralMultibrot.ActualShortestSectorInverse
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.PrimitiveMarkedContacts GeneralMultibrot.RayPullbackLanding

/-- Every endpoint-lift landing is a true cluster point of the same
interior inverse sheet at the common original landing. -/
theorem inverse_boundary_landing_in_cluster {d : ℕ} (hd : 2≤d) {c y w : ℂ}
    (hc : c∈multibrotSet d) {S : Set ℂ} {g : ℂ→ℂ} {A B e : ℝ}
    (hAB : A<B) (he : e∈closure (Ioo A B))
    (hStrip : ∀ t>0,∀ θ∈Ioo A B,physicalStrip hd c (t,θ)∈S)
    {j : ℤ} (hSheet : ∀ t>0,∀ θ∈Ioo A B,
      g (physicalStrip hd c (t,θ))=physicalStrip hd c (t/d,(θ+j)/d))
    (hland : e∈landingAngles d hd c y)
    (hland' : (e+j)/d∈landingAngles d hd c w) :
    w∈TauCeti.clusterSetOn g (S∩ball y 1) y := by
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hZA : Tendsto (fun t=>physicalStrip hd c (t,e)) (𝓝[>] 0) (𝓝 y) := by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hland
  have hRA0 : Tendsto (fun t=>physicalStrip hd c (t,(e+j)/d)) (𝓝[>] 0) (𝓝 w) := by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hland'
  have hdDiv : Tendsto (fun t : ℝ=>t/d) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have h := (show Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const (d:ℝ)
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hd0
  have hRA : Tendsto (fun t=>physicalStrip hd c (t/d,(e+j)/d)) (𝓝[>] 0) (𝓝 w) :=
    hRA0.comp hdDiv
  rw [TauCeti.mem_clusterSetOn_iff_forall_exists]
  intro ε hε δ hδ
  let ρ := min δ 1
  have hρ : 0<ρ := lt_min hδ one_pos
  obtain ⟨t,ht,htZ,htR⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
    ((hZA.eventually (ball_mem_nhds _ (half_pos hρ))).and
      (hRA.eventually (ball_mem_nhds _ (half_pos hε))))).exists
  have hZ : Continuous (fun θ : ℝ=>physicalStrip hd c (t,θ)) :=
    continuousOn_univ.1 ((continuousOn_physicalStrip hd hc).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun θ _=>ht))
  have hR : Continuous (fun θ : ℝ=>physicalStrip hd c (t/d,(θ+j)/d)) :=
    continuousOn_univ.1 ((continuousOn_physicalStrip hd hc).comp
      (by fun_prop : Continuous (fun θ : ℝ=>(t/d,(θ+j)/d))).continuousOn
      (fun θ _=>div_pos ht hd0))
  have hZn : ∀ᶠ θ in 𝓝 e,physicalStrip hd c (t,θ)∈ball (physicalStrip hd c (t,e)) (ρ/2) :=
    hZ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hρ))
  have hRn : ∀ᶠ θ in 𝓝 e,physicalStrip hd c (t/d,(θ+j)/d)∈ball (physicalStrip hd c (t/d,(e+j)/d)) (ε/2) :=
    hR.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))
  obtain ⟨θ,⟨hZθ,hRθ⟩,hθ⟩ := (mem_closure_iff_nhds.1 he) _ (hZn.and hRn)
  change θ∈Ioo A B at hθ
  let z := physicalStrip hd c (t,θ)
  have hzS : z∈S := hStrip t ht θ hθ
  have hz : dist z y<ρ := (dist_triangle z (physicalStrip hd c (t,e)) y).trans_lt (by
    change dist z (physicalStrip hd c (t,e))<ρ/2 at hZθ
    change dist (physicalStrip hd c (t,e)) y<ρ/2 at htZ
    linarith)
  have hg : dist (g z) w<ε := by
    rw [hSheet t ht θ hθ]
    apply (dist_triangle _ (physicalStrip hd c (t/d,(e+j)/d)) _).trans_lt
    change dist (physicalStrip hd c (t/d,(θ+j)/d)) (physicalStrip hd c (t/d,(e+j)/d))<ε/2 at hRθ
    change dist (physicalStrip hd c (t/d,(e+j)/d)) w<ε/2 at htR
    linarith
  exact ⟨z,⟨hzS,mem_ball.2 (hz.trans_le (min_le_right _ _))⟩,hz.trans_le (min_le_left _ _),hg⟩

/-- Connected local approach regions force all preimage boundary-ray
limits belonging to this analytic inverse sheet to coincide. -/
theorem inverse_cluster_subsingleton {d : ℕ} (hd : 2≤d) {c y : ℂ} {S : Set ℂ}
    {g : ℂ→ℂ} (hg : ContinuousOn g S)
    (hInv : ∀ z∈S,criticalIter d c (g z)=z)
    (hApproach : TauCeti.IsPreconnectedApproachAt S y) :
    (TauCeti.clusterSetOn g (S∩ball y 1) y).Subsingleton := by
  let U := S∩ball y 1
  have hA : TauCeti.IsPreconnectedApproachAt U y := by
    rw [TauCeti.isPreconnectedApproachAt_def] at hApproach ⊢
    intro V hV
    obtain ⟨T,hT,hsub,hConn⟩ := hApproach (V∩ball y 1) (inter_mem hV (ball_mem_nhds _ one_pos))
    refine ⟨T,hT,hsub.trans inter_subset_left,?_⟩
    have he : U∩T=S∩T := by
      dsimp [U]
      ext z
      constructor
      · rintro ⟨⟨hzS,_⟩,hzT⟩;exact ⟨hzS,hzT⟩
      · rintro ⟨hzS,hzT⟩;exact ⟨⟨hzS,(hsub hzT).2⟩,hzT⟩
    rw [he]
    exact hConn
  let K := closedBall (0:ℂ) (max 1 (1+‖y‖+‖c‖))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hgK : MapsTo g U K := by
    intro z hz
    have he := hInv z hz.1
    have ht := congrArg norm (show (g z)^d=z-c by
      unfold criticalIter at he
      linear_combination he)
    rw [norm_pow] at ht
    have hB : ‖z-c‖≤1+‖y‖+‖c‖ := by
      have h1 := norm_sub_le z c
      have h2 := norm_add_le (z-y) y
      rw [sub_add_cancel] at h2
      have h3 := mem_ball_iff_norm.1 hz.2
      linarith
    change g z∈closedBall (0:ℂ) (max 1 (1+‖y‖+‖c‖))
    rw [mem_closedBall_zero_iff]
    by_contra! hh
    have hnorm : 1≤‖g z‖ := (le_max_left _ _).trans hh.le
    have hpow : ‖g z‖≤‖g z‖^d := by simpa only [pow_one] using pow_le_pow_right₀ hnorm (show 1≤d by omega)
    linarith [le_max_right (1:ℝ) (1+‖y‖+‖c‖)]
  have hC := TauCeti.isPreconnected_clusterSetOn hK hgK (hg.mono inter_subset_left) hA
  have hFiber : TauCeti.clusterSetOn g U y⊆{w : ℂ | criticalIter d c w=y} := by
    intro w hw
    change criticalIter d c w=y
    by_contra hne
    let ε := dist (criticalIter d c w) y/3
    have hε : 0<ε := by exact div_pos (dist_pos.2 hne) (by norm_num)
    have hF : Continuous (criticalIter d c) := by unfold criticalIter;fun_prop
    obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.1 (hF.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (criticalIter d c w) hε))
    obtain ⟨z,hz,hzy,hgz⟩ := TauCeti.mem_clusterSetOn_iff_forall_exists.1 hw δ hδ ε hε
    have hclose := hsmall (mem_ball.2 hgz)
    change criticalIter d c (g z)∈ball (criticalIter d c w) ε at hclose
    rw [hInv z hz.1] at hclose
    have h := dist_triangle (criticalIter d c w) z y
    rw [dist_comm (criticalIter d c w) z] at h
    have h' := mem_ball.1 hclose
    dsimp [ε] at *
    linarith
  have hFin : (TauCeti.clusterSetOn g U y).Finite :=
    (actual_iterate_finite_fiber hd c 1 y).subset (by simpa only [iterate_one,preimage_singleton] using hFiber)
  exact hC.isDiscrete_iff_subsingleton.1 hFin.isDiscrete

end GeneralMultibrot.ActualShortestSectorInverse

namespace GeneralMultibrot.ActualShortestSectorInverse

/-- Actual shortest ray gap must contain the critical value. Otherwise a
single inverse sheet on its simply connected physical sector produces an
actual pair landing together at the prescribed noncritical predecessor,
with angular gap divided by d. -/
theorem shortest_gap_forces_critical_value {d : ℕ} (hd : 2≤d) {c y x : ℂ}
    (hc : c∈multibrotSet d) (hx : x≠0) (hPred : criticalIter d c x=y)
    {A B : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hA : A∈landingAngles d hd c y) (hB : B∈landingAngles d hd c y)
    {S : Set ℂ} (hSo : IsOpen S) (hSC : IsSimplyConnected S)
    (hApproach : TauCeti.IsPreconnectedApproachAt S y)
    (hStrip : ∀ t>0,∀ θ∈Ioo A B,physicalStrip hd c (t,θ)∈S)
    (hMin : ∀ α β,α∈landingAngles d hd c x→β∈landingAngles d hd c x→
      α<β→β<α+1→B-A≤β-α) : c∈S := by
  by_contra hcS
  obtain ⟨L,hLd,hLe⟩ := holomorphic_log hSo hSC
    ((differentiable_id.sub_const c).differentiableOn : DifferentiableOn ℂ (fun z=>z-c) S)
    (fun z hz he=>hcS (sub_eq_zero.1 he ▸ hz))
  let g : ℂ→ℂ := fun z=>exp (L z/(d:ℂ))
  have hg : ContinuousOn g S := (hLd.div_const _).cexp.continuousOn
  have hd0 : (d:ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hInv (z : ℂ) (hz : z∈S) : criticalIter d c (g z)=z := by
    unfold criticalIter g
    rw [← exp_nat_mul,show (d:ℂ)*(L z/(d:ℂ))=L z from by field_simp,hLe z hz]
    simp
  obtain ⟨j,hSheet⟩ := inverse_sheet_angle_on_strip hd hc hAB hg hInv hStrip
  let α := (A+(j:ℝ))/d
  let β := (B+(j:ℝ))/d
  have hPa : phaseAngle α^d=phaseAngle A := by
    rw [← phaseAngle_pow,show (d:ℝ)*α=A+j from by dsimp [α];field_simp,phaseAngle_add_int]
  have hPb : phaseAngle β^d=phaseAngle B := by
    rw [← phaseAngle_pow,show (d:ℝ)*β=B+j from by dsimp [β];field_simp,phaseAngle_add_int]
  have hPullA : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle α^d)) (𝓝[>] 0) (𝓝 y) := by rw [hPa];exact hA
  have hPullB : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle β^d)) (𝓝[>] 0) (𝓝 y) := by rw [hPb];exact hB
  obtain ⟨w,hwy,_,hw⟩ := ray_landing_pullback hd (globalChart d hd) hc (norm_phaseAngle α) hPullA
  obtain ⟨w',hw'y,_,hw'⟩ := ray_landing_pullback hd (globalChart d hd) hc (norm_phaseAngle β) hPullB
  have hClusterA := inverse_boundary_landing_in_cluster hd hc hAB
    (show A∈closure (Ioo A B) by rw [closure_Ioo hAB.ne];exact ⟨le_rfl,hAB.le⟩)
    hStrip hSheet hA hw
  have hClusterB := inverse_boundary_landing_in_cluster hd hc hAB
    (show B∈closure (Ioo A B) by rw [closure_Ioo hAB.ne];exact ⟨hAB.le,le_rfl⟩)
    hStrip hSheet hB hw'
  have hwEq : w=w' := inverse_cluster_subsingleton hd hg hInv hApproach hClusterA hClusterB
  subst w'
  have hwPow : w^d=x^d := by
    have h := hwy.trans hPred.symm
    unfold criticalIter at h
    exact add_right_cancel h
  have hw0 : w≠0 := by intro h;rw [h,zero_pow (by omega)] at hwPow;exact pow_ne_zero _ hx hwPow.symm
  have hR : (x/w)^d=1 := by rw [div_pow,hwPow,div_self (pow_ne_zero _ hx)]
  have hNorm := Complex.norm_eq_one_of_pow_eq_one hR (by omega : d≠0)
  obtain ⟨a,ha⟩ := exists_real_angle hNorm
  have he : phaseAngle ((d:ℝ)*a)=phaseAngle 0 := by rw [phaseAngle_pow,ha,hR,phaseAngle];simp
  obtain ⟨l,hl⟩ := phaseAngle_eq_iff.1 he
  have ha' : a=(l:ℝ)/d := by apply (eq_div_iff hdR.ne').2;linarith
  have hX : phaseAngle ((l:ℝ)/d)*w=x := by rw [← ha',ha,div_mul_cancel₀ _ hw0]
  have hα := landingAngles_rotate hd hc (show α∈landingAngles d hd c w from hw) l
  have hβ := landingAngles_rotate hd hc (show β∈landingAngles d hd c w from hw') l
  rw [hX] at hα hβ
  have hdiff : β+(l:ℝ)/d-(α+(l:ℝ)/d)=(B-A)/d := by dsimp [α,β];ring
  have hlt : α+(l:ℝ)/d<β+(l:ℝ)/d := by have hh := div_pos (sub_pos.2 hAB) hdR;linarith
  have hlt1 : β+(l:ℝ)/d<α+(l:ℝ)/d+1 := by
    have hh : (B-A)/d<1 := (div_lt_iff₀ hdR).2 (by
      have hd2 : (2:ℝ)≤d := by exact_mod_cast hd
      linarith)
    linarith
  have h := hMin _ _ hα hβ hlt hlt1
  rw [hdiff] at h
  have hd1 : (1:ℝ)<d := by exact_mod_cast (show 1<d by omega)
  exact (not_le_of_gt (div_lt_self (sub_pos.2 hAB) hd1)) h

end GeneralMultibrot.ActualShortestSectorInverse
