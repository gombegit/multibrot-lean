/- Hyperbolic polynomial-like filled boundary has zero area by
actual proper inverse disk holes, Koebe quarter and Lebesgue density.
The filled set itself may have nonempty interior or positive area.
No global expansion theorem or Julia removability is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveProperReturnInverseDisks
public import GeneralMultibrot.ActualAKLSDensityHoles

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveProperReturnInverseDisks
open GeneralMultibrot.ActualAKLSKoebePorosity GeneralMultibrot.ActualAKLSDensityHoles
namespace GeneralMultibrot.ActualPrimitiveHyperbolicBoundaryNull
set_option maxHeartbeats 5000000

theorem actual_inverse_trap_derivative_shrink {K U:Set ℂ}{F:ℂ→ℂ}{x:ℂ}
    (hChar:∀z:ℂ,z∈K↔∀j:ℕ,F^[j] z∈U)(hx:x∉interior K)
    {n:ℕ→ℕ}(hn:Tendsto n atTop atTop){g:ℕ→ℂ→ℂ}
    (hg:∀j,DifferentiableOn ℂ (g j) (ball (0:ℂ) 1))
    (hInj:∀j,InjOn (g j) (ball (0:ℂ) 1))(h0:∀j,g j 0=x)
    (hPath:∀j z,z∈ball (0:ℂ) 1→∀i<n j,F^[i] (g j z)∈U):
    Tendsto (fun j=>‖deriv (g j) 0‖) atTop (𝓝 0):=by
  apply tendsto_order.2
  refine ⟨fun r hr=>Eventually.of_forall fun j=>hr.trans_le (norm_nonneg _),?_⟩
  intro ε hε
  by_contra hno
  obtain ⟨s,hs,hS⟩:=exists_seq_forall_of_frequently (not_eventually.1 hno)
  have hAll:ball x (ε/4)⊆K:=by
    intro w hw
    apply (hChar w).2
    intro i
    obtain ⟨j,hj⟩:=((hn.comp hs).eventually_gt_atTop i).exists
    have hQ:=GeneralMultibrot.KoebeQuarter.quarter' (by norm_num:0<(1:ℝ)) (hg (s j)) (hInj (s j))
    have hRad:ε/4≤1*‖deriv (g (s j)) 0‖/4:=by
      have he:=le_of_not_gt (hS j)
      linarith
    have hQ':w∈g (s j) '' ball (0:ℂ) 1:=hQ (h0 (s j) ▸ ball_subset_ball hRad hw)
    obtain ⟨z,hz,rfl⟩:=hQ'
    exact hPath (s j) z hz i hj
  exact hx (interior_maximal hAll isOpen_ball (mem_ball_self (by positivity:0<ε/4)))

theorem actual_proper_hyperbolic_boundary_relative_holes {d:ℕ}(hd:2≤d)
    {F:ℂ→ℂ}{U V K Post:Set ℂ}{x:ℂ}
    (hUV:U⊆V)(hVo:IsOpen V)(hMap:MapsTo F U V)
    (A:DiskCoordinates U 0)(B:DiskCoordinates V (F 0))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPower:∀z∈ball (0:ℂ) 1,B.ψ (F (A.φ z))=ω*z^d)
    (hK:IsCompact K)(hChar:∀z:ℂ,z∈K↔∀j:ℕ,F^[j] z∈U)
    (hForward:MapsTo F (frontier K) (frontier K))
    (hPc:IsClosed Post)(hPO:Post⊆interior K)(hPost:∀j:ℕ,F^[j] 0∈Post)
    (hx:x∈frontier K):
    ∃κ:ℝ,0<κ∧∃S:ℕ→ℝ,∃w:ℕ→ℂ,(∀j,0<S j)∧Tendsto S atTop (𝓝 0)∧
      ∀j,ball (w j) (κ*S j)⊆Kᶜ∩closedBall x (S j):=by
  classical
  have hKc:IsClosed K:=hK.isClosed
  have hxK:x∈K:=by rw[←hKc.closure_eq];exact frontier_subset_closure hx
  have hOrbit:∀i:ℕ,F^[i] x∈U:=(hChar x).1 hxK
  have hForwardK:MapsTo F K K:=by
    intro z hz
    apply (hChar _).2
    intro j
    rw[←Function.iterate_succ_apply]
    exact (hChar z).1 hz (j+1)
  have hJc:IsCompact (frontier K):=hK.of_isClosed_subset isClosed_frontier
    hKc.frontier_subset
  obtain ⟨y,hy,hCl⟩:=hJc.exists_mapClusterPt_of_frequently
    (l:=atTop) (f:=fun j:ℕ=>F^[j] x)
    (Filter.Frequently.of_forall fun j=>(hForward.iterate j) hx)
  have hyK:y∈K:=by rw[←hKc.closure_eq];exact frontier_subset_closure hy
  have hyV:y∈V:=hUV (by simpa using (hChar y).1 hyK 0)
  obtain ⟨r₀,hr₀,hR₀⟩:=Metric.isOpen_iff.1 (hVo.inter hPc.isOpen_compl)
    y ⟨hyV,fun hp=>hy.2 (hPO hp)⟩
  let r:=r₀/4
  have hr:0<r:=by dsimp[r];positivity
  have hBcap:ball y (2*r)⊆V∩Postᶜ:=(ball_subset_ball (by dsimp[r];linarith)).trans hR₀
  obtain ⟨s,hs,hLim⟩:=hCl.tendsto_subseq
  have hY:y∈frontier K:=isClosed_frontier.mem_of_tendsto hLim (Eventually.of_forall fun j=>(hForward.iterate (s j)) hx)
  obtain ⟨j₀,hj₀⟩:=eventually_atTop.1 (hLim.eventually (ball_mem_nhds y (by positivity:0<r/4)))
  let N:ℕ→ℕ:=fun j=>s (j+j₀)
  have hN:Tendsto N atTop atTop:=hs.tendsto_atTop.comp (tendsto_add_atTop_nat j₀)
  let z:ℕ→ℂ:=fun j=>F^[N j] x
  have hz(j:ℕ):z j∈ball y (r/4):=hj₀ _ (by omega)
  have hwExists:∃w∈ball y (r/4),w∈Kᶜ:=by
    by_contra! h
    have hSub:ball y (r/4)⊆K:=fun w hw=>by simpa using h w hw
    have hI:=interior_maximal hSub isOpen_ball (mem_ball_self (by positivity:0<r/4))
    exact hY.2 hI
  obtain ⟨w,hw,hwK⟩:=hwExists
  obtain ⟨ε,hε,hεK⟩:=Metric.isOpen_iff.1 hKc.isOpen_compl w hwK
  let β:=min (ε/r) (1/4)
  have hβ:0<β:=lt_min (div_pos hε hr) (by norm_num)
  have hβ1:β≤1/4:=min_le_right _ _
  have hβR:β*r≤ε:=(le_div_iff₀ hr).1 (min_le_left _ _)

  let P(j:ℕ):ℂ→ℂ:=fun v=>z j+(r:ℂ)*v
  have hrC:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  have hPm(j:ℕ):MapsTo (P j) (ball (0:ℂ) 1) (ball y (2*r)):=by
    intro v hv
    rw [mem_ball,dist_eq_norm]
    have he:‖P j v-y‖≤‖z j-y‖+r*‖v‖:=by
      change ‖z j+(r:ℂ)*v-y‖≤_
      rw [show z j+(r:ℂ)*v-y=(z j-y)+(r:ℂ)*v by ring]
      simpa only [norm_mul,norm_real,Real.norm_of_nonneg hr.le] using norm_add_le (z j-y) ((r:ℂ)*v)
    have h1:‖z j-y‖<r/4:=by simpa only [mem_ball,dist_eq_norm] using hz j
    have h2:=mem_ball_zero_iff.1 hv
    nlinarith
  have hLift(j:ℕ):∃g:ℂ→ℂ,DifferentiableOn ℂ g (ball (0:ℂ) 1)∧
      InjOn g (ball (0:ℂ) 1)∧g 0=x∧(∀v∈ball (0:ℂ) 1,F^[N j] (g v)=P j v)∧
      (∀v∈ball (0:ℂ) 1,∀i<N j,F^[i] (g v)∈U):=by
    apply actual_proper_return_inverse_disk hd hUV hMap A B hω hPower (N j)
      ((differentiableOn_const _).add ((differentiableOn_const (r:ℂ)).mul differentiableOn_id))
    · intro v hv u hu he
      exact mul_left_cancel₀ hrC (add_left_cancel he)
    · exact fun v hv=>(hBcap (hPm j hv)).1
    · intro v hv l he
      apply (hBcap (hPm j hv)).2
      change P j v=F^[l] 0 at he
      rw [he]
      exact hPost l
    · change z j=z j+(r:ℂ)*0
      simp
    · intro i hi
      exact hOrbit i
  choose g hg hgi hg0 hgEq hgPath using hLift
  have hShrink:=actual_inverse_trap_derivative_shrink hChar hx.2 hN hg hgi hg0 hgPath
  let q(j:ℕ):ℂ:=(w-z j)/(r:ℂ)
  have hq(j:ℕ):‖q j‖≤1/2:=by
    change ‖(w-z j)/(r:ℂ)‖≤1/2
    rw [norm_div,norm_real,Real.norm_of_nonneg hr.le,div_le_iff₀ hr]
    have h1:‖w-y‖<r/4:=by simpa only [mem_ball,dist_eq_norm] using hw
    have h2:‖z j-y‖<r/4:=by simpa only [mem_ball,dist_eq_norm] using hz j
    have he:=dist_triangle w y (z j)
    rw [dist_comm y (z j),dist_eq_norm w (z j),dist_eq_norm w y,dist_eq_norm (z j) y] at he
    linarith
  have hGout(j:ℕ):g j '' ball (q j) β⊆Kᶜ:=by
    rintro _ ⟨v,hv,rfl⟩ hInK
    have hvD:v∈ball (0:ℂ) 1:=by
      apply mem_ball_zero_iff.2
      have he:=norm_add_le (v-q j) (q j)
      rw [sub_add_cancel] at he
      have hv' : ‖v-q j‖<β:=by simpa only [mem_ball,dist_eq_norm] using hv
      linarith [hq j]
    have hPK:P j v∈K:=hgEq j v hvD ▸ (hForwardK.iterate (N j)) hInK
    have hv' : ‖v-q j‖<β:=by simpa only [mem_ball,dist_eq_norm] using hv
    have hPε:P j v∈ball w ε:=by
      rw [mem_ball,dist_eq_norm]
      have he:P j v-w=(r:ℂ)*(v-q j):=by
        dsimp [P,q]
        field_simp [hrC] <;> ring
      rw [he,norm_mul,norm_real,Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_of_pos_left hv' hr).trans_le (by simpa [mul_comm] using hβR)
    exact hεK hPε hPK
  let S(j:ℕ):ℝ:=3*‖deriv (g j) 0‖
  let yHole(j:ℕ):ℂ:=g j (q j)
  have hHole(j:ℕ):=actual_univalent_relative_hole (hg j) (hgi j) (hq j) hβ hβ1 (hGout j)
  refine ⟨β/96,by positivity,S,yHole,fun j=>mul_pos (by norm_num) (hHole j).1,?_,?_⟩
  · simpa [S] using hShrink.const_mul 3
  · intro j
    change ball (g j (q j)) ((β/96)*(3*‖deriv (g j) 0‖))⊆Kᶜ∩closedBall x (3*‖deriv (g j) 0‖)
    rw [show (β/96)*(3*‖deriv (g j) 0‖)=β*‖deriv (g j) 0‖/32 by ring,←hg0 j]
    exact (hHole j).2
/-- Lebesgue density of K and actual exterior holes at every
frontier point imply volume(frontier K)=0. -/
theorem actual_proper_hyperbolic_boundary_null {d:ℕ}(hd:2≤d)
    {F:ℂ→ℂ}{U V K Post:Set ℂ}
    (hUV:U⊆V)(hVo:IsOpen V)(hMap:MapsTo F U V)
    (A:DiskCoordinates U 0)(B:DiskCoordinates V (F 0))
    {ω:ℂ}(hω:‖ω‖=1)(hPower:∀z∈ball (0:ℂ) 1,B.ψ (F (A.φ z))=ω*z^d)
    (hK:IsCompact K)(hChar:∀z:ℂ,z∈K↔∀j:ℕ,F^[j] z∈U)
    (hForward:MapsTo F (frontier K) (frontier K))
    (hPc:IsClosed Post)(hPO:Post⊆interior K)(hPost:∀j:ℕ,F^[j] 0∈Post):
    volume (frontier K)=0:=by
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards[actual_ae_no_exterior_relative_holes hK.isClosed.measurableSet] with x hx
  intro hJ
  have hxK:x∈K:=by rw[←hK.isClosed.closure_eq];exact frontier_subset_closure hJ
  exact hx hxK (actual_proper_hyperbolic_boundary_relative_holes hd hUV hVo hMap A B hω hPower hK hChar
    hForward hPc hPO hPost hJ)

end GeneralMultibrot.ActualPrimitiveHyperbolicBoundaryNull
