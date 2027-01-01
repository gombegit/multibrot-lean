/- Bounded finite chains in the actual physical thick core yield
an omitted target at a uniformly compact point of the real universal
cover. No path homotopy class or boundary landing is assumed. -/
module
public import GeneralMultibrot.ActualPhysicalNetPath
public import GeneralMultibrot.ActualOmittedCoverDensity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalHyperbolic
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_net_walk_lift {V:Set ℂ}{P:ℂ→ℂ}(hP:Univ V P)
    {n:ℕ}(x:Fin n→ℂ){r ρ:ℝ}(hρ:0<ρ)(hr:2*r≤ρ/2)
    (hBall:∀i,ball (x i) ρ⊆V){i j:Fin n}
    (w:(physicalNetGraph x r).Walk i j):
    ∀u∈ball (0:ℂ) 1,P u=x i →
      ∃v∈ball (0:ℂ) 1,P v=x j∧
        (1-‖u‖^2)*(1/3:ℝ)^w.length≤1-‖v‖^2:=by
  induction w with
  | nil=>
    intro u hu hPz
    exact ⟨u,hu,hPz,by simp⟩
  | @cons i k j hadj w ih=>
    intro u hu hPz
    obtain ⟨v,hv,hPv,hGap⟩:=actual_universal_one_disk_step hP hρ (hBall i)
      ((show dist (x k) (x i)<2*r by rw [dist_comm];exact hadj.2).le.trans hr) hu hPz
    obtain ⟨z,hz,hPz',hGap'⟩:=ih v hv hPv
    refine ⟨z,hz,hPz',?_⟩
    have hh:=mul_le_mul_of_nonneg_right hGap (pow_nonneg (by norm_num :0≤(1/3:ℝ)) w.length)
    calc
      _=((1-‖u‖^2)/3)*(1/3:ℝ)^w.length:=by
        simp only [SimpleGraph.Walk.length_cons,pow_succ];ring
      _≤(1-‖v‖^2)*(1/3:ℝ)^w.length:=hh
      _≤_:=hGap'

theorem actual_thick_core_cover_omission_radius {R μ:ℝ}(hR:0≤R)(hμ:0<μ):
    ∃a:ℝ,0<a∧a<1∧∀{K V:Set ℂ}{P:ℂ→ℂ}(hP:Univ V P)
      (hK:IsPreconnected K){p q:ℂ},p∈K → q∈K → P 0=p →
      ∀s:ℝ,0<s → K⊆closedBall p (R*s) →
      (∀z∈K,ball z (μ*s)⊆V) →
      ∃w∈ball (0:ℂ) 1,P w=q∧‖w‖≤a:=by
  let B:=(1+24*R/μ)^2
  obtain ⟨N,hN⟩:=exists_nat_gt B
  let A:=(1/3:ℝ)^(N+2)
  have hA0:0<A:=by dsimp[A];positivity
  have hA1:A<1:=pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let a:=Real.sqrt (1-A)
  have ha0:0<a:=Real.sqrt_pos.2 (sub_pos.2 hA1)
  have ha1:a<1:= (Real.sqrt_lt (sub_nonneg.2 hA1.le) (by norm_num)).2 (by linarith)
  refine ⟨a,ha0,ha1,?_⟩
  intro K V P hP hK p q hp hq hP0 s hs hKball hBall
  let r:=μ*s/8
  let ρ:=μ*s
  have hr:0<r:=by dsimp[r];positivity
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hBnd:0≤R*s:=by positivity
  obtain ⟨n,x,hx,hsep,hCover,hPack⟩:=actual_physical_finite_net hBnd hr hKball
  have hnB:(n:ℝ)≤B:=by
    have H: (n:ℝ)≤(R*s+r/3)^2/(r/3)^2:=(le_div_iff₀ (sq_pos_of_pos (by positivity :0<r/3))).2 hPack
    have he:(R*s+r/3)^2/(r/3)^2=B:=by dsimp[r,B];field_simp [hμ.ne',hs.ne'] <;>ring
    rwa [he] at H
  have hnN:n<N:=by exact_mod_cast hnB.trans_lt hN
  obtain ⟨i,j,w,hpi,hqj,hLen⟩:=actual_net_bounded_walk hK x hr hx hCover hp hq
  have hStep:2*r≤ρ/2:=by dsimp[r,ρ];linarith [mul_pos hμ hs]
  obtain ⟨u,hu,huP,huGap⟩:=actual_universal_one_disk_step hP hρ (hBall p hp)
    ((show dist (x i) p<r by rwa [dist_comm]).le.trans (by linarith[hr,hStep])) h00 hP0
  obtain ⟨v,hv,hvP,hvGap⟩:=actual_net_walk_lift hP x hρ hStep
    (fun i=>hBall _ (hx i)) w u hu huP
  obtain ⟨z,hz,hzP,hzGap⟩:=actual_universal_one_disk_step hP hρ (hBall _ (hx j))
    (hqj.le.trans (by linarith[hr,hStep])) hv hvP
  have H0:(1/3:ℝ)≤1-‖u‖^2:=by simpa using huGap
  have H1:(1/3:ℝ)^(w.length+1)≤1-‖v‖^2:=by
    calc
      _=(1/3:ℝ)*(1/3:ℝ)^w.length:=by rw [pow_succ,mul_comm]
      _≤(1-‖u‖^2)*(1/3:ℝ)^w.length:=mul_le_mul_of_nonneg_right H0 (pow_nonneg (by norm_num) _)
      _≤_:=hvGap
  have H2:(1/3:ℝ)^(w.length+2)≤1-‖z‖^2:=by
    have H: (1/3:ℝ)^(w.length+1)/3≤(1-‖v‖^2)/3:=div_le_div_of_nonneg_right H1 (by norm_num)
    rw [show w.length+2=(w.length+1)+1 by omega,pow_succ]
    have HH:(1/3:ℝ)^(w.length+1)*(1/3)≤(1-‖v‖^2)/3:=by
      simpa [div_eq_mul_inv,one_div] using H
    exact HH.trans hzGap
  have H3:A≤1-‖z‖^2:=(pow_le_pow_of_le_one (by norm_num :0≤(1/3:ℝ)) (by norm_num) (by omega)).trans H2
  have hza:‖z‖≤a:=by
    dsimp[a]
    apply Real.le_sqrt_of_sq_le
    linarith
  exact ⟨z,hz,hzP,hza⟩

theorem actual_thick_core_omission_contraction {R μ:ℝ}(hR:0≤R)(hμ:0<μ):
    ∃c:ℝ,0<c∧c<1∧∀{U V K:Set ℂ}{P:ℂ→ℂ},
      IsOpen U → IsOpen V → U⊆V → Univ V P → IsPreconnected K →
      ∀p q:ℂ,p∈K → q∈K → p∈U → q∉U → P 0=p →
      ∀s:ℝ,0<s → K⊆closedBall p (R*s) →
      (∀z∈K,ball z (μ*s)⊆V) → lam V p≤c*lam U p:=by
  obtain ⟨a,ha0,ha1,H⟩:=actual_thick_core_cover_omission_radius hR hμ
  obtain ⟨c,hc0,hc1,hc⟩:=ActualOmittedCoverDensity.actual_omitted_cover_density_uniform ha0 ha1
  refine ⟨c,hc0,hc1,?_⟩
  intro U V K P hU hV hUV hP hK p q hp hq hpU hqU hP0 s hs hKball hBall
  obtain ⟨w,hw,hwP,hwa⟩:=H hP hK hp hq hP0 s hs hKball hBall
  exact hc hU hV hUV hpU hP hP0 w hwa (hwP.symm ▸ hqU)

end GeneralMultibrot.ActualCircleEnergySeparation
