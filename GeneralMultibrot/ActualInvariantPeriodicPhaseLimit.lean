/-
Private GeneralMultibrot research development.
The full normalized circular phase limit of every actual invariant
periodic access. Includes genuine ray landing at this exact phase.
-/
module
public import GeneralMultibrot.ActualInvariantPeriodicExteriorAccess
public import GeneralMultibrot.InvariantAccessPhaseLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.InvariantAccessPhaseLimit GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualInvariantPeriodicPhaseLimit
set_option maxHeartbeats 1800000

theorem invariant_exterior_access_periodic_ray_and_limit {d m : ℕ} (hd : 2≤d) (hm : 0<m) {c b : ℂ}
    (hc : c∈multibrotSet d) {r L : ℝ} (hr : 0<r) (hL : 1<L)
    {γ : ℝ→ℂ} (hγ : ContinuousOn γ (Ioo 0 r))
    (hOut : ∀ t∈Ioo 0 r,γ t∉filledJuliaSet d c)
    (hMap : ∀ t∈Ioo 0 (r/L),(criticalIter d c)^[m] (γ t)=γ (L*t))
    (hLim : Tendsto γ (𝓝[>] 0) (𝓝 b)) :
    ∃ u : ℂ,‖u‖=1 ∧ u^(d^m)=u ∧
      Tendsto (fun t=>globalPhi d hd c (γ t)) (𝓝[>] 0) (𝓝 u) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b) := by
  let F := fun t=>globalPhi d hd c (γ t)
  have hDom (t : ℝ) (ht : t∈Ioo 0 r) : (c,γ t)∈dynamicalDomain d := by
    change greenPotential d c 0<greenPotential d c (γ t)
    rw [greenPotential_zero_of_mem hd hc]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  have hF : ContinuousOn F (Ioo 0 r) :=
    (globalChart d hd).phi_cont.comp (continuousOn_const.prodMk hγ) hDom
  have hNorm (t : ℝ) (ht : t∈Ioo 0 r) : 1<‖F t‖ := by
    have he := (globalChart d hd).phi_norm _ (hDom t ht)
    change ‖F t‖=Real.exp (greenPotential d c (γ t)) at he
    rw [he,Real.one_lt_exp_iff]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  have hL0 : 0<L := zero_lt_one.trans hL
  have hEq (t : ℝ) (ht : t∈Ioo 0 (r/L)) : F (L*t)=F t^(d^m) := by
    have ht' : t∈Ioo 0 r := ⟨ht.1,ht.2.trans (div_lt_self hr hL)⟩
    have he := globalPhi_iterate d hd (hDom t ht') m
    change globalPhi d hd c ((criticalIter d c)^[m] (γ t))=F t^(d^m) at he
    rw [hMap t ht] at he
    exact he
  have hD : 2≤d^m := by
    have h := one_lt_pow₀ (by omega : 1<d) hm.ne'
    omega
  obtain ⟨u,w,s,hu,huP,hw,hs,hCircle,hOrbit⟩ := invariant_exterior_phase_limit hD hL hr hF hNorm hEq
  obtain ⟨y,hyFix,hyJ,hyL⟩ := periodic_ray_lands hd (globalChart d hd) hc
    hu (m:=m) hm huP
  have hAngular := angular_landing hd (globalChart d hd) hc hu hw hyL
  have hcn (a : ℝ) (ha : 1<a) (b₀ : ℝ) (hb₀ : 0<b₀) :
      Tendsto (fun n : ℕ=>b₀/a^n) atTop (𝓝[>] (0:ℝ)) := by
    have ha0 : 0<a := zero_lt_one.trans ha
    have ha' : 1/a<1 := (div_lt_one ha0).2 ha
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0≤1/a) ha').const_mul b₀
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall (fun n=>div_pos hb₀ (pow_pos ha0 _))⟩
    convert h using 1
    · funext n;simp [div_pow,div_eq_mul_inv]
    · simp
  have hSeq : Tendsto (fun n : ℕ=>s/L^n) atTop (𝓝[>] (0:ℝ)) := hcn L hL s hs
  have hγSeq := hLim.comp hSeq
  have hScale : Tendsto (fun n : ℕ=>(1/((d^m:ℕ):ℝ))^n) atTop (𝓝[>] (0:ℝ)) := by
    have hdR : 1<((d^m:ℕ):ℝ) := by exact_mod_cast (show 1<d^m by omega)
    simpa only [div_pow,one_pow] using hcn ((d^m:ℕ):ℝ) hdR 1 one_pos
  have hChiSeq := hAngular.comp hScale
  have htr : ∀ᶠ n : ℕ in atTop,s/L^n∈Ioo 0 r := by
    apply hSeq.eventually
    exact Ioo_mem_nhdsGT hr
  have he : (fun n : ℕ=>γ (s/L^n)) =ᶠ[atTop]
      (fun n : ℕ=>globalChi d hd c (Complex.exp ((((1/((d^m:ℕ):ℝ))^n:ℝ):ℂ)*w)*u)) := by
    filter_upwards [htr] with n hn
    have he := (globalChart d hd).chi_phi _ (hDom _ hn)
    change globalChi d hd c (F (s/L^n))=γ (s/L^n) at he
    rw [hOrbit n] at he
    exact he.symm
  have hb : b=y := tendsto_nhds_unique hγSeq (hChiSeq.congr' he.symm)
  exact ⟨u,hu,huP,hCircle,hb.symm ▸ hyL⟩

end GeneralMultibrot.ActualInvariantPeriodicPhaseLimit
