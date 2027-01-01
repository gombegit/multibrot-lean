/-
Fatou critical capture for the genuine selected marked value-phase
return F=f_c^n:U→V with U⊂⊂V and injective earlier tail f_c^(n−1).
The global iterate may have unrelated critical values; only the
actual selected components of the repeated contracting-disk pullbacks
are used. Thus an attracting fixed anchor in the raw return forces
its sole critical value c to have its entire return orbit in U.
-/
module
public import GeneralMultibrot.ActualMarkedReturnPhaseSeparation
public import GeneralMultibrot.ParameterFatou
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph
public import GeneralMultibrot.ActualMovingFilledHull
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Ball.Exterior

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualMovingFilledHull
namespace GeneralMultibrot.ActualRestrictedAttractingCapture
set_option maxHeartbeats 2600000

theorem actual_restricted_attracting_critical_value_survives {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c y b:ℂ}{V:Set ℂ}(hVo:IsOpen V)(hVb:Bornology.IsBounded V)(hVf:IsPreconnected Vᶜ)
    (hUy:orbitPoint d c y n=y)(hyV:y∈V)
    (hUin:connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) y⊆V)
    (hInj:InjOn ((criticalIter d c)^[n-1])
      (connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) y))
    (hb:PeriodicPointOfPeriod d c b n)(hbμ:‖cycleMultiplier d c b n‖<1)
    (hbU:b∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) y):
    ∀ k:ℕ,((criticalIter d c)^[n])^[k] c∈
      connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) y:=by
  classical
  let f:=criticalIter d c
  let F:=f^[n]
  let G:=f^[n-1]
  let U:=connectedComponentIn (F⁻¹' V) y
  let μ:=cycleMultiplier d c b n
  have hbU':b∈U:=hbU
  have hFb:F b=b:=hb.2
  have hFo:IsOpenMap F:=iterate_isOpenMap hd c n
  have hFc:Continuous F:=return_continuous d c n
  have hUo:IsOpen U:=(hVo.preimage hFc).connectedComponentIn
  have hUb:Bornology.IsBounded U:=(iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _)
  obtain ⟨R,hR,hRU⟩:=Metric.isOpen_iff.1 hUo _ hbU'
  obtain ⟨r,ρ,hr,hρ0,hρ1,hcontract⟩:=attracting_return_disk hb hbμ
  let δ:=min R r
  have hδ:0<δ:=lt_min hR hr
  let B:=ball b δ
  have hBU:B⊆U:=(ball_subset_ball (min_le_left _ _)).trans hRU
  have hbB:b∈B:=mem_ball_self hδ
  have hBf:IsPreconnected Bᶜ:=by
    change IsPreconnected (ball b δ)ᶜ
    rw [←interior_closedBall b hδ.ne',←closure_compl]
    exact (TauCeti.isPathConnected_compl_closedBall (by simp [Complex.rank_real_complex]) b δ).isConnected.isPreconnected.closure
  have hBret:∀ z∈B,∀ k:ℕ,F^[k] z∈B:=by
    intro z hz k
    have h:=hcontract z (ball_subset_ball (min_le_right _ _) hz) k
    change ‖F^[k] z-b‖≤ρ^k*‖z-b‖ at h
    exact mem_ball_iff_norm.2 (h.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ0 hρ1.le)).trans_lt
      (mem_ball_iff_norm.1 hz)))
  let W:ℕ→Set ℂ:=Nat.rec B (fun _ P=>connectedComponentIn (F⁻¹' P) b)
  have hW0:W 0=B:=rfl
  have hWs(k:ℕ):W (k+1)=connectedComponentIn (F⁻¹' W k) b:=rfl
  have hbW:∀ k:ℕ,b∈W k:=by
    intro k;induction k with
    | zero=>exact hbB
    | succ k ih=>rw [hWs];exact mem_connectedComponentIn (by change F b∈W k;rwa [hFb])
  have hWc:∀ k:ℕ,IsPreconnected (W k):=by
    intro k;cases k with
    | zero=>exact (convex_ball b δ).isPreconnected
    | succ k=>exact isPreconnected_connectedComponentIn
  have hWo:∀ k:ℕ,IsOpen (W k):=by
    intro k;induction k with
    | zero=>exact isOpen_ball
    | succ k ih=>rw [hWs];exact (ih.preimage hFc).connectedComponentIn
  have hWmap(k:ℕ):MapsTo F (W (k+1)) (W k):=by
    rw [hWs];exact connectedComponentIn_subset _ _
  have hWU:∀ k:ℕ,W k⊆U:=by
    intro k;induction k with
    | zero=>exact hBU
    | succ k ih=>
      rw [show U=connectedComponentIn (F⁻¹' V) b from connectedComponentIn_eq hbU']
      exact (hWc (k+1)).subset_connectedComponentIn (hbW (k+1)) (fun z hz=>hUin (ih (hWmap k hz)))
  have hWb(k:ℕ):Bornology.IsBounded (W k):=hUb.subset (hWU k)
  have hWf:∀ k:ℕ,IsPreconnected (W k)ᶜ:=by
    intro k;induction k with
    | zero=>exact hBf
    | succ k ih=>rw [hWs];exact actual_return_source_full hd (hWo k) (hWb k) ih
  have hWim(k:ℕ):F '' W (k+1)=W k:=by
    have hb':F b∈W k:=by rw [hFb];exact hbW k
    have h:=phase_image_component (i:=n) hd c (show n≤n from le_rfl) (hWo k) (hWb k) hb'
    have hcomp:connectedComponentIn (W k) b=W k:=
      subset_antisymm (connectedComponentIn_subset _ _) ((hWc k).subset_connectedComponentIn (hbW k) subset_rfl)
    rw [hWs]
    change F '' connectedComponentIn (F⁻¹' W k) b=W k
    change F '' connectedComponentIn (F⁻¹' W k) b=connectedComponentIn (((criticalIter d c)^[n-n])⁻¹' W k) (F b) at h
    simpa only [Nat.sub_self,iterate_zero,preimage_id,hFb,hcomp] using h
  have hhit:∃k:ℕ,c∈W k:=by
    by_contra! hNo
    have hBij(k:ℕ):BijOn F (W (k+1)) (W k):=by
      refine ⟨hWmap k,?_,?_⟩
      · let J:=G '' W (k+1)
        have hJo:IsOpen J:=iterate_isOpenMap hd c (n-1) _ (hWo (k+1))
        have hJc:IsPreconnected J:=(hWc (k+1)).image _ (return_continuous d c (n-1)).continuousOn
        have hFG(z:ℂ):f (G z)=F z:=by
          have he: f (f^[n-1] z)=f^[(n-1).succ] z:=(iterate_succ_apply' (f:=f) (n-1) z).symm
          rw [show (n-1).succ=n by omega] at he
          exact he
        have hJmap:MapsTo f J (W k):=by
          rintro _ ⟨z,hz,rfl⟩
          rw [hFG]
          exact hWmap k hz
        have hinj:=noncritical_full_sheet_inj hd c hJo hJc (hWb k) (hWf k) (hNo k) hJmap
        intro z hz x hx he
        apply hInj (hWU (k+1) hz) (hWU (k+1) hx)
        exact hinj ⟨z,hz,rfl⟩ ⟨x,hx,rfl⟩ (by change f (G z)=f (G x);rw [hFG z,hFG x,he])
      · intro z hz
        rw [←hWim k] at hz
        exact hz
    have hIter:∀ k:ℕ,BijOn (F^[k]) (W k) B:=by
      intro k;induction k with
      | zero=>
        rw [hW0,iterate_zero]
        exact bijOn_id _
      | succ k ih=>
        simpa only [iterate_succ] using ih.comp (hBij k)
    obtain ⟨M,hM⟩:=isBounded_iff_forall_norm_le.1 hUb
    have hBd(k:ℕ):1≤‖μ‖^k*(M/(δ/2)):=by
      have hDiff:DifferentiableOn ℂ (F^[k]) (W k):=by
        have hh:∀ z:ℂ,DifferentiableAt ℂ (F^[k]) z:=by
          intro z
          change DifferentiableAt ℂ ((criticalIter d c)^[n])^[k] z
          rw [←iterate_mul]
          exact (hasDerivAt_orbitPoint d c z (n*k)).differentiableAt
        exact fun z _=>(hh z).differentiableWithinAt
      let e:=DifferentiableOn.toOpenPartialHomeomorph hDiff (hWo k) (hIter k).injOn
      have heS:e.source=W k:=DifferentiableOn.toOpenPartialHomeomorph_source hDiff (hWo k) (hIter k).injOn
      have heT:e.target=B:=(DifferentiableOn.toOpenPartialHomeomorph_target hDiff (hWo k) (hIter k).injOn).trans (hIter k).image_eq
      have heA(z:ℂ):e z=F^[k] z:=DifferentiableOn.toOpenPartialHomeomorph_apply hDiff (hWo k) (hIter k).injOn z
      let I:ℂ→ℂ:=e.symm
      have hI:DifferentiableOn ℂ I B:=by
        have heq:(F^[k]) '' W k=B:=(hIter k).image_eq
        rw [←heq]
        exact DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hDiff (hWo k) (hIter k).injOn
      have hIb:I b=b:=by
        have he':e b=b:=(heA b).trans ((show IsFixedPt F b from hFb).iterate k)
        change e.symm b=b
        exact (congrArg e.symm he').symm.trans (e.left_inv (show b∈e.source from heS.symm ▸ hbW k))
      have hId:HasDerivAt I (deriv I b) b:=(hI.differentiableAt (isOpen_ball.mem_nhds hbB)).hasDerivAt
      have hFd:HasDerivAt (F^[k]) (μ^k) (I b):=by
        rw [hIb]
        exact HasDerivAt.iterate b (hasDerivAt_orbitPoint d c b n) hFb k
      have hCd:=hFd.comp b hId
      have hMul:μ^k*deriv I b=1:=hCd.unique ((hasDerivAt_id' b).congr_of_eventuallyEq (by
        filter_upwards [ball_mem_nhds b hδ] with z hz
        change (F^[k]) (e.symm z)=z
        rw [←heA]
        exact e.right_inv (heT.symm ▸ hz)))
      have hδ2:0<δ/2:=half_pos hδ
      have hδlt:δ/2<δ:=half_lt_self hδ
      have hCauchy:DiffContOnCl ℂ I (ball b (δ/2)):=hI.diffContOnCl_ball (closedBall_subset_ball hδlt)
      have hMajor:‖deriv I b‖≤M/(δ/2):=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ2 hCauchy (fun z hz=>
          hM _ (hWU k (heS ▸ e.map_target (heT.symm ▸ sphere_subset_ball hδlt hz))))
      have hNorm:‖μ‖^k*‖deriv I b‖=1:=by rw [←norm_pow,←norm_mul,hMul,norm_one]
      rw [←hNorm]
      exact mul_le_mul_of_nonneg_left hMajor (pow_nonneg (norm_nonneg _) _)
    have hlim:Tendsto (fun k:ℕ=>‖μ‖^k*(M/(δ/2))) atTop (𝓝 0):=
      by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg μ) hbμ).mul_const (M/(δ/2))
    obtain ⟨k,hk⟩:=(hlim.eventually_lt_const (by norm_num: (0:ℝ)<1)).exists
    exact (not_lt_of_ge (hBd k)) hk
  obtain ⟨j,hj⟩:=hhit
  have hOrbitPartial:∀ i≤j,F^[i] c∈W (j-i):=by
    intro i
    induction i with
    | zero=>intro _;simpa
    | succ i ih=>
      intro hi
      have he:=ih (by omega)
      rw [iterate_succ_apply']
      have hi':j-i=(j-(i+1))+1:=by omega
      rw [hi'] at he
      exact hWmap _ he
  have hjB:F^[j] c∈B:=by simpa only [Nat.sub_self,hW0] using hOrbitPartial j le_rfl
  intro k
  by_cases hk:k≤j
  · exact hWU _ (hOrbitPartial k hk)
  · have he:k=k-j+j:=by omega
    rw [he,iterate_add_apply]
    exact hBU (hBret _ hjB _)

end GeneralMultibrot.ActualRestrictedAttractingCapture
